import Proofs.Combinatorics.GNRSTilesMeeting

/-!
# The middle tile relative to the entire initial support

Every edge leaving the middle tile either leaves the full strip
or heads into one of the flanks. The first case is impossible at
a middle vertex. The second starts on one of the two new bars.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph List Disc Set
open GNRS.Strip (Corners)

universe u
variable {V : Type u} {G H : SimpleGraph V}
  {L M N W U O X Y  : List V} {a b c x y z w : V}
  {S T D K F : Set V} {d : Corners V}
  {l r i j t : ℕ} {pin : Bool → ℕ → V} {bar : ℕ → Set V}
variable {R : Set V}

theorem Bisection.remaining (E : Bisection G S d l r i pin bar)
    (hx : x ∈ E.B) (old : x ∈ nodes d.rim) : x ∈ nodes (E.site.right E.M).rim := by
  rw [E.site.right_nodes]
  rw [rotated_nodes E.site.rotation] at old
  simp only [mem_nodes,List.mem_cons,List.mem_append] at old
  rcases old with rfl|h|rfl|h
  · exact .inl (by simp [Depth.segment])
  · exact .inr h
  · exact .inl (by simp [Depth.segment])
  exact (Set.disjoint_left.mp E.before h hx).elim

namespace Division
variable (E : Division G S d l r i j pin bar)

/-- Both bar interiors avoid the entire original rectangle boundary. -/
theorem fresh : Disjoint (nodes E.P ∪ nodes E.Q) (nodes d.rim) := by
  refine Set.disjoint_union_left.mpr ⟨E.first.fresh,Set.disjoint_left.mpr ?_⟩
  intro x hx old
  have h : x ∈ nodes E.rightPath :=
    List.mem_cons_of_mem _ (mem_append_left _ hx)
  have inside := E.second.split.left (E.two.symm.subset h).1
  exact Set.disjoint_left.mp E.second.fresh hx (E.first.remaining inside old)

/-- The new corner record uses W,N on the old rim, as opposed
to the original strip's two exposed flank paths. -/
def center (W N : List V) : Corners V :=
  ⟨pin true i,E.U₁,pin true j,E.U₂ ++ d.b :: (W ++ d.c :: E.O₂),
    pin false j,E.O₁,pin false i,E.O₀ ++ d.r :: (N ++ d.a :: E.U₀)⟩

theorem order (W N : List V) : d.patch W N ~r (E.center W N).rim := by
  simpa [Corners.patch,Corners.rim,Depth.Strip.four,center,E.upper,E.lower] using
    (List.isRotated_append (l := d.a :: E.U₀)
      (l' := pin true i :: (E.U₁ ++ pin true j :: (E.U₂ ++ d.b :: (W ++ d.c ::
        (E.O₂ ++ pin false j :: (E.O₁ ++ pin false i :: (E.O₀ ++ d.r :: N))))))))

theorem fronts (W N : List V) :
    (E.center W N).fronts E.Q E.P.reverse = nodes E.leftPath ∪ nodes E.rightPath := by
  change nodes E.rightPath ∪ nodes (Depth.segment (pin false i) E.P.reverse (pin true i)) = _
  rw [← Depth.Strip.reverse,nodes_reverse,Set.union_comm]
/-- Inside the original strip, every exit starts on one of
the two new bars. -/
theorem leave (hx : x ∈ E.B) (hy : y ∈ S \ E.B) (e : G.Adj x y) :
    x ∈ nodes E.leftPath ∪ nodes E.rightPath := by
  rcases E.edges (E.middle_sub hx) hy.1 e with h|h|h
  · exact .inl (E.one.subset ⟨h.1,hx⟩)
  · exact (hy.2 h.2).elim
  exact .inr (E.two.subset ⟨hx,h.1⟩)

/-- A middle vertex cannot be an exit of the full strip, since
those exits are confined to the original flanks. -/
theorem inner : Disjoint (d.fronts d.W d.N) E.B :=
  Set.disjoint_union_left.mpr
    ⟨E.flanks.2.mono_right Set.subset_union_right,
     E.flanks.1.mono_right Set.subset_union_left⟩

#print axioms Bisection.remaining
#print axioms fresh
#print axioms center
#print axioms order
#print axioms fronts
#print axioms leave
#print axioms inner

end Division
end GNRS.Tiles
