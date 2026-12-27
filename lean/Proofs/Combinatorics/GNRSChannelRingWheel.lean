import Proofs.Combinatorics.GNRSCylinderChannel

/-!
# Partitioning a simple circuit into wheel blocks

All available columns can be drawn from a single old tile. Start
reading the circuit with its chosen blocks. Append the remainder
of the circuit to the last block, preserving the contact vertices
of every chosen column.
-/

namespace GNRS.Flat.Wheel
open SimpleGraph Set Disc Round List

variable {V : Type*} {G : SimpleGraph V} {n : ℕ} {P Q : List V}
  {f : Fin n → List V}

private theorem ends (h : P ≠ []) :
    ∃ x y, (∃ L, P = x :: L) ∧ ∃ L, P = L ++ [y] := by
  cases P with
  | nil => contradiction
  | cons x P =>
    exact ⟨x,_,⟨P,rfl⟩,_,(List.dropLast_append_getLast h).symm⟩

/-- A partition into nonempty lists automatically gives the required
simple paths inside blocks and the actual edges across all seams. -/
theorem of_parts (hn : 4 ≤ n) (ne : ∀ i, f i ≠ [])
    (h : Circuit G ((finRange n).flatMap f)) : ∃ W : Wheel G n, W.block = f := by
  choose x y first last using fun i => ends (ne i)
  have nd := List.nodup_flatMap.mp h.nd
  have chain : ((finRange n).flatMap f).IsChain G.Adj := by
    apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
    intro a b L R e
    exact h.edge (show Step ((finRange n).flatMap f) a b from ⟨L,R,e⟩).next
  refine ⟨⟨hn,x,y,f,fun i => ⟨first i,last i,?_,nd.1 _ (mem_finRange i)⟩,?_,?_⟩,rfl⟩
  · exact chain.infix (List.infix_of_mem_flatten (List.mem_map_of_mem (mem_finRange i)))
  · intro i j eq
    obtain ⟨t,r⟩ := Boundary.roll hn eq
    have k := flat_rotation f r
    obtain ⟨a,e⟩ := last i
    obtain ⟨b,u⟩ := first j
    apply h.edge
    apply Disc.Next.rotate _ k.symm
    simp only [List.flatMap_cons,e,u,List.append_assoc,List.cons_append,List.nil_append]
    exact Disc.Next.open_arc _ _ _ _
  intro i j diff
  exact Set.disjoint_left.mpr (nd.2.forall (mem_finRange i) (mem_finRange j) diff)

/-- Add unused vertices at the end of the last prescribed block. -/
def finish (f : Fin n → List V) (Q : List V) (i : Fin n) :=
  if i.val+1 = n then f i ++ Q else f i

theorem finish_full (f : Fin n → List V) (Q : List V) (i) : f i <+: finish f Q i := by
  rw [finish]
  split
  · exact List.prefix_append _ _
  exact ⟨[],by simp⟩

theorem finish_all (hn : 0 < n) (f : Fin n → List V) (Q : List V) :
    (finRange n).flatMap (finish f Q) = (finRange n).flatMap f ++ Q := by
  cases n with
  | zero => omega
  | succ m =>
    have first : (finRange m).flatMap (fun i => finish f Q i.castSucc) =
        (finRange m).flatMap (fun i => f i.castSucc) := by
      apply List.flatMap_congr
      intro i _
      simp [finish,show i.val ≠ m by omega]
    rw [List.finRange_succ_last,List.flatMap_append,List.flatMap_append,
      List.flatMap_map,List.flatMap_map,first]
    simp [finish]

/-- The designated blocks are kept in their order. The actual
circuit is used in full, possibly with a new initial vertex. -/
theorem retain (hn : 4 ≤ n) (ne : ∀ i, f i ≠ []) (h : Circuit G P)
    (sub : (finRange n).flatMap f <:+: P) :
    ∃ W : Wheel G n, P ~r W.rim ∧ ∀ i, f i <+: W.block i := by
  obtain ⟨L,R,rfl⟩ := sub
  have e : (L ++ (finRange n).flatMap f ++ R) ~r
      (finRange n).flatMap (finish f (R ++ L)) := by
    rw [finish_all (by omega)]
    simpa only [List.append_assoc] using
      (List.isRotated_append (l := L) (l' := (finRange n).flatMap f ++ R))
  have c : Circuit G ((finRange n).flatMap (finish f (R ++ L))) :=
    ⟨e.nodup_iff.mp h.nd,h.long.trans_eq e.perm.length_eq,fun _ _ k => h.edge (k.rotate e.symm)⟩
  obtain ⟨W,b⟩ := of_parts hn (fun i => (finish_full _ _ i).isInfix.ne_nil (ne i)) c
  exact ⟨W,by rw [rim,b]; exact e,fun i => by rw [b]; exact finish_full _ _ i⟩

#print axioms of_parts
#print axioms finish_full
#print axioms finish_all
#print axioms retain

end GNRS.Flat.Wheel
