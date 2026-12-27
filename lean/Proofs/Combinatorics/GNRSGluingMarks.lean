import Proofs.Combinatorics.GNRSGluingArcs
import Proofs.Combinatorics.GNRSChannelRingRetain
import Proofs.Combinatorics.GNRSRoundFourMeeting

/-!
# Marked vertices on one wheel

Vertices chosen in columns with increasing offsets occur in this order
on the rim. With uniqueness of arcs this compares the seams of a strip
with the sides of the sectors of an annulus. The last lemmas compute
where a sector meets the outer and the inner rim of its annulus.
-/

noncomputable section
namespace GNRS.Tiles
open SimpleGraph List Disc Flat Flat.Channel Column Round

section Marks
variable {V : Type*} {G : SimpleGraph V} {n : ℕ}
  {R L X Y Z : List V} {p q r s : V}

theorem marks_from (W : Wheel G n) (o : Fin n) :
    ∀ (L : List (Fin n × V)) (l : ℕ), l ≤ n → (∀ a ∈ L, l ≤ offset o a.1) →
      L.Pairwise (fun a b => offset o a.1 < offset o b.1) → (∀ a ∈ L, a.2 ∈ W.block a.1) →
      L.map Prod.snd <+ W.run o l n
  | [],_,_,_,_,_ => by simp
  | a :: L,l,ln,lo,inc,mem => by
    have ha := lo a mem_cons_self
    have an := offset_lt o a.1
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp inc
    have t := marks_from W o L (offset o a.1+1) (by omega) (fun b hb => first b hb) rest
      (fun b hb => mem b (mem_cons_of_mem _ hb))
    have e : W.run o l n = W.run o l (offset o a.1) ++
        (W.block a.1 ++ W.run o (offset o a.1+1) n) := by
      unfold Wheel.run
      rw [Strip.arc_split _ ha an,spin_offset,List.append_assoc]
    rw [e,List.map_cons]
    refine sublist_append_of_sublist_right ?_
    exact ((List.singleton_sublist.mpr (mem a mem_cons_self)).append t)

/-- Vertices in columns with increasing offsets are met in this order. -/
theorem marks (W : Wheel G n) (o : Fin n) (L : List (Fin n × V))
    (inc : L.Pairwise (fun a b => offset o a.1 < offset o b.1))
    (mem : ∀ a ∈ L, a.2 ∈ W.block a.1) : L.map Prod.snd <+ W.run o 0 n :=
  marks_from W o L 0 (Nat.zero_le _) (fun _ _ => Nat.zero_le _) inc mem

theorem marks_three (W : Wheel G n) (o : Fin n) {i j k : Fin n}
    (ij : offset o i < offset o j) (jk : offset o j < offset o k)
    (hp : p ∈ W.block i) (hq : q ∈ W.block j) (hr : r ∈ W.block k) :
    [p,q,r] <+ W.run o 0 n := by
  have := marks W o [(i,p),(j,q),(k,r)] (by simp; omega) (by simp [hp,hq,hr])
  simpa using this

namespace Arc

/-- A vertex between p and r in some reading lies on the arc. -/
theorem between (nd : R.Nodup) (rot : R ~r L) (h : [p,q,r] <+ L) (a : Arc R p Z r) :
    q ∈ Z := by
  obtain ⟨A,B,rfl,hp,h₁⟩ := List.cons_sublist_iff.mp h
  obtain ⟨C,F,rfl,hq,h₂⟩ := List.cons_sublist_iff.mp h₁
  obtain ⟨A₁,A₂,rfl⟩ := List.append_of_mem hp
  obtain ⟨F₁,F₂,rfl⟩ := List.append_of_mem (List.singleton_sublist.mp h₂)
  have b : Arc R p (A₂ ++ (C ++ F₁)) r := by
    refine ⟨F₂ ++ A₁,rot.trans ?_⟩
    have := List.isRotated_append (l := A₁) (l' := p :: (A₂ ++ (C ++ F₁)) ++ r :: F₂)
    simpa using this
  rw [a.unique nd b]
  simp [hq]

/-- An arc through q is the join of its two parts. -/
theorem through (nd : R.Nodup) (h : Arc R p Z r) (m : q ∈ Z) (a : Arc R p X q)
    (b : Arc R q Y r) : Z = X ++ q :: Y := by
  obtain ⟨A,B,rfl⟩ := List.append_of_mem m
  obtain ⟨c,d⟩ := h.parts
  rw [a.unique nd c,b.unique nd d]

theorem mem_left (h : Arc R p X q) : p ∈ R := h.choose_spec.mem_iff.mpr (by simp)
theorem mem_right (h : Arc R p X q) : q ∈ R := h.choose_spec.mem_iff.mpr (by simp)

theorem sub (h : Arc R p X q) : nodes (Depth.segment p X q) ⊆ nodes R := by
  obtain ⟨Y,h⟩ := h
  intro z m
  refine h.mem_iff.mpr ?_
  simp only [Depth.segment,mem_nodes,mem_cons,mem_append,not_mem_nil,or_false] at m ⊢
  tauto

end Arc
end Marks

section Sectors
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {D : Column.Rotation G}
  {a b c d : V} {L O U W X Y P Q : List V} {S : Set V}
  {C : Sheet D S L} {H : Sheet D S O}

/-- A sector meets the outer rim exactly in its own outer side. -/
theorem sector_outer (r : C.Cuts H a b c d U W X Y P Q)
    (s : C.Split H r.sheet r.flip.sheet) :
    r.sheet.face ∩ nodes L = nodes (Depth.segment a U b) := by
  rw [s.outer]
  apply Set.Subset.antisymm
  · rintro x ⟨m,l⟩
    rw [Sheet.Cuts.nodes_quad] at m
    rcases m with (m|m)|(m|m)
    · exact m
    · exact (Set.disjoint_left.mp r.sep l (r.lower m)).elim
    · exact ((r.left.inside m).2 (.inl l)).elim
    exact ((r.right.inside m).2 (.inl l)).elim
  intro x m
  exact ⟨by rw [Sheet.Cuts.nodes_quad]; exact .inl (.inl m),r.upper m⟩

/-- A sector meets the inner rim exactly in its own inner side. -/
theorem sector_inner (r : C.Cuts H a b c d U W X Y P Q)
    (s : C.Split H r.sheet r.flip.sheet) :
    r.sheet.face ∩ nodes O = nodes (Depth.segment c X d) := by
  have sub : nodes O ⊆ H.face := fun _ m => H.rim m
  apply Set.Subset.antisymm
  · rintro x ⟨m,l⟩
    have m : x ∈ nodes (Depth.Strip.four a U b Q d X.reverse c P.reverse) :=
      (s.inner.subset ⟨m,sub l⟩).1
    rw [Sheet.Cuts.nodes_quad] at m
    rcases m with (m|m)|(m|m)
    · exact (Set.disjoint_left.mp r.sep (r.upper m) l).elim
    · exact m
    · exact ((r.left.inside m).2 (.inr (sub l))).elim
    exact ((r.right.inside m).2 (.inr (sub l))).elim
  intro x m
  exact ⟨r.sheet.rim (by
    change x ∈ nodes _
    rw [Sheet.Cuts.nodes_quad]; exact .inl (.inr m)),r.lower m⟩

end Sectors

#print axioms marks
#print axioms marks_three
#print axioms Arc.between
#print axioms Arc.through
#print axioms sector_outer
#print axioms sector_inner
end GNRS.Tiles
