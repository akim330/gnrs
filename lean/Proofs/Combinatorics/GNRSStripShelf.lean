import Proofs.Combinatorics.GNRSStripSector
import Proofs.Combinatorics.GNRSChannelAnnulusArm

/-!
# Horizontal arcs and their two incident radial paths

The fence is the union of the middle arc and the two legs to
the active rim. All its contacts with the intermediate wheel are
accounted for. A complementary arc can be followed to any column
outside the angular span, then along that column back to its pin.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Flat Set List

variable {V : Type*} {G : SimpleGraph V} {n d a c t : ℕ}
    {U : Channel G n d} {S K O L Y D : Set V} {o i j k : Fin n} {A : List V}

/-- On a level t, leave the two actual traces of the legs out of L. -/
abbrev Shelf (U : Channel G n d) (t : ℕ) (o i j : Fin n) (L Y : Set V) :=
  Panel (U.wheel t) o i j (nodes (U.run t i)) (nodes (U.run t j)) L Y

def spanPath (U : Channel G n d) (t c : ℕ) (i j : Fin n) (L : Set V) :=
  nodes (U.leg t c i) ∪ L ∪ nodes (U.leg t c j)

namespace Survey
variable (s : Survey U S K a c) (at' : a < t) (tc : t < c)
include s at' tc

theorem shelf (o : Fin n) (ne : i ≠ j) : ∃ L Y, Shelf U t o i j L Y := by
  have pos := s.pos
  have size := s.size
  have cut (k : Fin n) : ∃ A, A <:+: (U.wheel t).block k ∧ nodes A = nodes (U.run t k) := by
    rcases U.run_block (r := t) (by omega) (by omega) k with h|h
    · exact ⟨_,h,rfl⟩
    exact ⟨_,h,nodes_reverse⟩
  exact Panel.exists_panel o ne (cut i) (cut j)

lemma spoke (k : Fin n) : (s.P.induce (nodes (U.leg t c k))).Connected :=
  s.planar at' tc.le (U.leg_band (by omega) tc.le s.size k)
    (U.leg_line (by omega) tc.le s.size k).conn

lemma foot (k : Fin n) :
    nodes (U.leg t c k) ∩ nodes (U.wheel t).rim = nodes (U.run t k) :=
  U.leg_rim (by omega) le_rfl tc s.size k

lemma arch (p : Shelf U t o i j L Y) :
    spanPath U t c i j L ∩ nodes (U.wheel t).rim =
      nodes (U.run t i) ∪ L ∪ nodes (U.run t j) := by
  rw [spanPath,union_inter_distrib_right,union_inter_distrib_right,s.foot at' tc,
    s.foot at' tc,inter_eq_self_of_subset_left p.on_rim]

omit s at' tc in
lemma spare (x : Disjoint D (nodes (U.leg t c i)))
    (y : Disjoint D (nodes (U.leg t c j))) : D ∩ spanPath U t c i j L ⊆ L := by
  rintro z ⟨m,(h|h)|h⟩
  · exact (Set.disjoint_left.mp x m h).elim
  · exact h
  exact (Set.disjoint_left.mp y m h).elim

/-- Join the two legs through the full interval including both
end traces. The resulting set is exactly the fence. -/
lemma arch_conn (p : Shelf U t o i j L Y) :
    (s.P.induce (spanPath U t c i j L)).Connected := by
  let T := nodes (U.run t i) ∪ L ∪ nodes (U.run t j)
  have first (k : Fin n) : U.stop (t-1) k ∈ U.run t k :=
    (U.run_line (by omega) (by have := s.size; omega) k).start
  have meet (k : Fin n) : U.stop (t-1) k ∈ U.leg t c k :=
    (U.leg_line (by omega) tc.le s.size k).start
  have row : (s.P.induce T).Connected :=
    s.planar at' tc.le (fun _ m => .inl ⟨t,le_rfl,by omega,p.closed m⟩)
      (p.full ⟨_,.inl (.inl (first i))⟩)
  have e : nodes (U.leg t c i) ∪ T ∪ nodes (U.leg t c j) = spanPath U t c i j L := by
    have sub : T ⊆ spanPath U t c i j L := by
      unfold T
      rw [← s.arch at' tc p]
      exact inter_subset_left
    exact Set.Subset.antisymm
      (union_subset (union_subset (fun _ h => .inl (.inl h)) sub) subset_union_right)
      (fun _ m => m.imp_left fun h => h.imp_right fun r => .inl (.inr r))
  rw [← e]
  exact induce_union_connected
    (induce_union_connected (s.spoke at' tc i).preconnected row.preconnected
      ⟨_,meet i,.inl (.inl (first i))⟩).preconnected (s.spoke at' tc j).preconnected
    ⟨_,.inr (.inr (first j)),meet j⟩

lemma fence (p : Shelf U t o i j L Y)
    (b : Bracket s.P A O (U.stop (c-1) i) (U.stop (c-1) j)) :
    Fence s.P (spanPath U t c i j L) O A (U.stop (c-1) i) (U.stop (c-1) j) :=
  ⟨s.arch_conn at' tc p,.inl (.inl (U.leg_line (by omega) tc.le s.size i).finish),
    .inr (U.leg_line (by omega) tc.le s.size j).finish,b.clear,b.away⟩

lemma escape (p : Shelf U t o i j L Y) (outside : k ∉ spread o i j)
    (x : V) (m : x ∈ (U.wheel t).rim) (free : x ∉ spanPath U t c i j L) :
    Via s.P (spanPath U t c i j L)ᶜ x (U.stop (c-1) k) := by
  let C := spanPath U t c i j L
  have y : x ∈ Y := by
    have h : x ∈ nodes (U.wheel t).rim := m
    rw [p.cover,← s.arch at' tc p] at h
    exact h.resolve_left fun q => free q.1
  have off : Y ⊆ Cᶜ := by
    intro v m e
    apply Set.disjoint_left.mp p.away _ m
    rw [← s.arch at' tc p]
    exact ⟨e,p.far m⟩
  have sep (z : Fin n) (ne : k ≠ z) :
      Disjoint (nodes (U.leg t c k)) (nodes (U.leg t c z)) :=
    (U.private_dis (by omega) s.size ne).mono (U.leg_sub (by omega) s.size k)
      (U.leg_sub (by omega) s.size z)
  have dis : nodes (U.leg t c k) ⊆ Cᶜ := by
    rintro z h ((u|u)|u)
    · exact Set.disjoint_left.mp (sep i (by rintro rfl; simp [spread] at outside)) h u
    · have cut : z ∈ nodes (U.run t k) := by
        rw [← s.foot at' tc]
        exact ⟨h,p.on_rim u⟩
      exact off (p.outside k outside (U.run_sub (by omega) (by have := s.size; omega) k cut))
        (.inl (.inr u))
    exact Set.disjoint_left.mp (sep j (by rintro rfl; simp [spread] at outside)) h u
  have row := s.planar at' tc.le (B := Y)
    (fun _ m => .inl ⟨t,le_rfl,by omega,p.far m⟩) (p.remote ⟨x,y⟩)
  have leg := U.leg_line (a := t) (by omega) tc.le s.size k
  have meet := p.outside k outside (U.stop_block (a := t) (by omega)
    (by have := s.size; omega) k)
  exact (Via.along row off y meet).trans
    (Via.along (s.spoke at' tc k) dis leg.start leg.finish)

end Survey
#print axioms Shelf
#print axioms spanPath
#print axioms Survey.shelf
#print axioms Survey.spoke
#print axioms Survey.foot
#print axioms Survey.arch
#print axioms Survey.spare
#print axioms Survey.arch_conn
#print axioms Survey.fence
#print axioms Survey.escape
end GNRS.Strip
