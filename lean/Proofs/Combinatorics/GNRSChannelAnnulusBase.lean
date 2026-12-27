import Proofs.Combinatorics.GNRSCylinderChannel
import Proofs.Combinatorics.GNRSBendBank

/-!
# Branch sets obtained from a channel

Use each entire wheel block. The interior of a radial path is
assigned to its final block, leaving the first retained wheel
unchanged. In particular all blocks of the first row are still
available for attaching the ends of a matching.
-/

namespace GNRS.Flat.Channel
open SimpleGraph Disc Set

variable {V : Type*} {H : SimpleGraph V} {n d a r s : ℕ} {i j : Fin n}
  (U : Channel H n d)

/-- The selected part of a channel, starting at row a and using
q additional rows. The radial path entering the first row is omitted. -/
def band (a q : ℕ) : Set V :=
  {z | (∃ r, a ≤ r ∧ r ≤ a+q ∧ z ∈ nodes (U.wheel r).rim) ∨
    (∃ r, a ≤ r ∧ r < a+q ∧ ∃ i, z ∈ nodes (U.mid r i))}

/-- Cell at relative row r with incoming radial path interior. -/
def base (a : ℕ) (i : Fin n) (r : ℕ) :=
  nodes ((U.wheel (a+r)).block i) ∪ {z | 0 < r ∧ z ∈ nodes (U.mid (a+r-1) i)}

theorem begin_row : U.base a i 0 = nodes ((U.wheel a).block i) := by
  ext z
  simp [base]

theorem next_row :
    U.base a i (r+1) = nodes ((U.wheel (a+r+1)).block i) ∪ nodes (U.mid (a+r) i) := by
  ext z
  simp [base,← Nat.add_assoc]

theorem core (a i r) : nodes ((U.wheel (a+r)).block i) ⊆ U.base a i r :=
  subset_union_left

theorem reach {q : ℕ} (hr : r ≤ q) : U.base a i r ⊆ U.band a q := by
  rintro z (wheel | ⟨pos,mid⟩)
  · exact .inl ⟨a+r,by omega,by omega,(U.wheel _).sub _ wheel⟩
  exact .inr ⟨a+r-1,by omega,by omega,i,mid⟩

/-- The named endpoints of the paths arriving at the first retained
row lie in their own first blocks. -/
theorem root (ha : 1 ≤ a) (hd : a ≤ d) (i : Fin n) :
    U.stop (a-1) i ∈ U.base a i 0 := by
  rw [U.begin_row]
  have h := U.last (a-1) (by omega) i
  rw [Nat.sub_add_cancel ha] at h
  exact h

/-- Each radial path without its first endpoint is still a nonempty
simple path, attached to the final block by its last vertex. -/
theorem tail (hr : r < d) (i : Fin n) :
    (U.mid r i ++ [U.stop r i]).IsChain H.Adj ∧
      (U.mid r i ++ [U.stop r i]).Nodup ∧
      (H.induce (nodes (U.mid r i ++ [U.stop r i]))).Connected := by
  have e := U.path r hr i
  have chain : (U.mid r i ++ [U.stop r i]).IsChain H.Adj := e.chain.tail
  exact ⟨chain,e.nd.tail,chain_connected chain (by simp)⟩

theorem landing (hr : r < d) (i : Fin n) :
    (H.induce (nodes ((U.wheel (r+1)).block i) ∪ nodes (U.mid r i))).Connected := by
  have c := ((U.wheel (r+1)).line i).conn
  have last : U.stop r i ∈ nodes ((U.wheel (r+1)).block i) := U.last r hr i
  have joined := induce_union_connected c.preconnected (U.tail hr i).2.2.preconnected
    ⟨_,last,by simp⟩
  have eq : nodes ((U.wheel (r+1)).block i) ∪ nodes (U.mid r i ++ [U.stop r i]) =
      nodes ((U.wheel (r+1)).block i) ∪ nodes (U.mid r i) := by
    ext z
    simp only [mem_nodes,List.mem_append,List.mem_singleton,Set.mem_union]
    exact ⟨fun h => h.elim Or.inl (fun k => k.elim Or.inr (fun e => .inl (e ▸ last))),
      fun h => h.imp_right Or.inl⟩
  rwa [eq] at joined

theorem base_conn (hd : a+r ≤ d) (i : Fin n) : (H.induce (U.base a i r)).Connected := by
  cases r with
  | zero => rw [U.begin_row]; exact ((U.wheel _).line i).conn
  | succ r => rw [U.next_row]; exact U.landing (by omega) _

theorem base_dis (hr : a+r ≤ d) (hs : a+s ≤ d) (ne : i ≠ j ∨ r ≠ s) :
    Disjoint (U.base a i r) (U.base a j s) := by
  apply Set.disjoint_left.mpr
  rintro z (left | ⟨pr,u⟩) (right | ⟨ps,v⟩)
  · by_cases eq : r = s
    · subst s
      exact Set.disjoint_left.mp ((U.wheel _).apart _ _ (ne.resolve_right (not_ne_iff.mpr rfl)))
        left right
    exact Set.disjoint_left.mp (U.apart _ hr _ hs (by omega)) ((U.wheel _).sub _ left)
      ((U.wheel _).sub _ right)
  · exact Set.disjoint_left.mp (U.clear _ (by omega) _ _ hr) v ((U.wheel _).sub _ left)
  · exact Set.disjoint_left.mp (U.clear _ (by omega) _ _ hs) u ((U.wheel _).sub _ right)
  exact Set.disjoint_left.mp (U.disjoint _ (by omega) _ (by omega) _ _ (by omega)) u v

theorem inj (ha : 1 ≤ a) (hd : a ≤ d) : Function.Injective (U.stop (a-1)) := by
  intro i j eq
  by_contra ne
  exact Set.disjoint_left.mp (U.base_dis (a := a) (r := 0) (s := 0) hd hd (.inl ne))
    (U.root ha hd i) (eq.symm ▸ U.root ha hd j)

theorem base_across (a r) (step : Boundary.Next i j) :
    Touch H (U.base a i r) (U.base a j r) := by
  let W := U.wheel (a+r)
  exact ⟨W.stop i,U.core _ _ _ (W.line i).finish,
    W.start j,U.core _ _ _ (W.line j).start,W.join _ _ step⟩

theorem base_down (hd : a+r < d) (i : Fin n) :
    Touch H (U.base a i r) (U.base a i (r+1)) := by
  rw [U.next_row]
  refine ⟨U.start (a+r) i,U.core _ _ _ (U.first _ hd i),?_⟩
  have h := (U.path _ hd i).chain
  unfold Depth.segment at h
  cases e : U.mid (a+r) i with
  | nil =>
    rw [e,List.nil_append] at h
    exact ⟨_,.inl (U.last _ hd i),(List.isChain_cons_cons.mp h).1⟩
  | cons x L =>
    rw [e,List.cons_append] at h
    exact ⟨x,.inr (by simp),(List.isChain_cons_cons.mp h).1⟩

theorem clock_step {o : Fin n} (h : Bend.clock o i + 1 = Bend.clock o j) :
    Boundary.Next i j := by
  unfold Boundary.Next
  unfold Bend.clock at h
  split_ifs at h <;> omega

#print axioms base_conn
#print axioms base_dis
#print axioms inj
#print axioms base_across
#print axioms base_down
#print axioms clock_step

end GNRS.Flat.Channel
