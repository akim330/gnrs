import Proofs.Combinatorics.GNRSChannelRingRails
import Proofs.Combinatorics.GNRSChannelRingWheel

/-!
# Closing a tile row around a prescribed family of blocks

Use the first path in full and omit the two endpoints from the
returning path. The two families need only meet on their specified
seams. A tight family at each seam pins down the identification.
-/

namespace GNRS.Tiles
open SimpleGraph Set Disc List Flat Round

variable {V : Type*} {G H : SimpleGraph V} {S T L R : Set V} {d r s k : ℕ}
  {x y : ℕ → V} {a b : V} {P Q : List V} {f : Fin k → List V}

private theorem length_lower {α : Type*} (I : List α) (t : α → List V)
    (ne : ∀ i, t i ≠ []) : I.length ≤ (I.flatMap t).length := by
  induction I with
  | nil => simp
  | cons i I ih =>
    have z := List.length_pos_iff.mpr (ne i)
    rw [List.length_cons,List.flatMap_cons,List.length_append]
    omega

/-- The first path must include all k consecutive blocks of the
chosen radial reserve. -/
theorem close_paths (p : Line G a b P) (q : Line H b a Q) (ab : a ≠ b)
    (meet : ∀ z ∈ P, z ∈ Q → z = a ∨ z = b)
    (hk : 4 ≤ k) (ne : ∀ i, f i ≠ []) (win : (finRange k).flatMap f <:+: P) :
    ∃ W : Wheel (G ⊔ H) k, nodes W.rim = nodes P ∪ nodes Q ∧ (∀ i, f i <+: W.block i) ∧
      ∃ Z, Q = b :: (Z ++ [a]) ∧ (P ++ Z) ~r W.rim := by
  obtain ⟨Z,rfl⟩ := path_form q.first q.last ab.symm
  obtain ⟨nb,t⟩ := List.nodup_cons.mp q.nd
  have e := List.nodup_append'.mp t
  have clean : (P ++ Z).Nodup := by
    refine List.nodup_append'.mpr ⟨p.nd,e.1,?_⟩
    intro z m n
    rcases meet z m (by simp [n]) with rfl|rfl
    · exact e.2.2 n (List.mem_singleton.mpr rfl)
    exact nb (List.mem_append_left _ n)
  have enough : 3 ≤ (P ++ Z).length := by
    have l := (length_lower (finRange k) f ne).trans win.length_le
    rw [List.length_finRange] at l
    rw [List.length_append]
    omega
  have c : Circuit (G ⊔ H) (P ++ Z) := by
    refine ⟨clean,enough,?_⟩
    intro u v h
    exact ((next_split clean p.first p.last ab).mp h).imp
      (fun z => z.rel p.chain) (fun z => z.rel q.chain)
  obtain ⟨W,rot,part⟩ := Wheel.retain hk ne c
    (win.trans (List.prefix_append P Z).isInfix)
  refine ⟨W,?_,part,Z,rfl,rot⟩
  ext z
  simp only [mem_nodes,← rot.mem_iff,List.mem_append,List.mem_cons,List.not_mem_nil,
    or_false,Set.mem_union]
  constructor
  · exact fun h => h.imp_right (fun m => .inr (.inl m))
  rintro (m|rfl|m|rfl)
  · exact .inl m
  · exact .inl p.finish
  · exact .inr m
  exact .inl p.start

namespace Rails

variable (A : Rails G S L R d x y) (B : Rails H T R L d y x)
  (meet : S ∩ T = L ∪ R)
  (l : B.TightR ∨ A.TightL) (r' : A.TightR ∨ B.TightL)

include meet l r'

theorem touch {z : V} (hr : r ≤ d) (hs : s ≤ d)
    (a : z ∈ A.path r) (b : z ∈ B.path s) : r = s ∧ (z = x r ∨ z = y r) := by
  rcases meet.subset ⟨A.sub r hr a,B.sub s hs b⟩ with m|m
  · obtain ⟨eq,u⟩ := B.contact A l hs hr b a m
    exact ⟨eq.symm,.inl (u.trans (congrArg x eq))⟩
  obtain ⟨eq,u⟩ := A.contact B r' hr hs a b m
  exact ⟨eq,.inr u⟩

theorem disjoint (hr : r ≤ d) (hs : s ≤ d) (ne : r ≠ s) :
    Disjoint (nodes (A.path r) ∪ nodes (B.path r)) (nodes (A.path s) ∪ nodes (B.path s)) := by
  apply Set.disjoint_left.mpr
  rintro z (m|m) (n|n)
  · exact Set.disjoint_left.mp (A.apart r hr s hs ne) m n
  · exact ne (A.touch B meet l r' hr hs m n).1
  · exact ne (A.touch B meet l r' hs hr n m).1.symm
  exact Set.disjoint_left.mp (B.apart r hr s hs ne) m n

#print axioms touch
#print axioms disjoint

end Rails

#print axioms close_paths
end GNRS.Tiles
