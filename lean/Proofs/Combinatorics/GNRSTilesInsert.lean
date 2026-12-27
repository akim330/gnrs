import Proofs.Combinatorics.GNRSTilesMiddle

/-!
# An insertion at the two new cuts

Keep the very same paid set and compressed torso. The middle
piece is itself admissible for strip surgery, while both discarded
flanks are present as separate rectangular disk patches.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles.Division
open SimpleGraph List Disc Set
open GNRS.Strip (Corners Carve Insert Belt Marks)

universe u
variable {V : Type u} {G : SimpleGraph V}
  {X Y : List V} {S T A K Z R : Set V} {d : Corners V} {F D : Set (List V)}
  {l r i j : ℕ} {pin : Bool → ℕ → V} {bar : ℕ → Set V}

/-- The middle piece can be substituted in a carving of any
larger graph in which the old two flanks were the only exits. -/
theorem carve (E : Division G T (d.box X Y) l r i j pin bar)
    (old : Carve G K d T X Y F) (p : Disc.Patch G E.B E.middleBox.rim D) :
    Carve G K (E.center d.W d.N) E.B E.Q E.P.reverse D := by
  refine ⟨E.middle_sub.trans old.sub,p,?_,?_,E.right_line,?_,E.middle.frame⟩
  · rw [← rotated_nodes (E.order d.W d.N)]
    exact (E.meet (R := nodes d.rim) old.meet).2.1
  · intro x hx y hy edge
    rw [E.fronts]
    by_cases yt : y ∈ T
    · exact E.leave hx ⟨yt,hy.2⟩ edge
    exact (Set.disjoint_left.mp E.inner
      (old.exit x (E.middle_sub hx) y ⟨hy.1,yt⟩ edge) hx).elim
  have line := E.left_line.reverse
  rw [leftPath,Depth.Strip.reverse] at line
  exact line

theorem insert (E : Division (torso G ((S \ Z) \ A)) T (d.box X Y) l r i j pin bar)
    (old : Insert G S R Z d A T X Y F)
    (p : Disc.Patch (torso G ((S \ Z) \ A)) E.B E.middleBox.rim D) :
    Insert G S R Z (E.center d.W d.N) A E.B E.Q E.P.reverse D :=
  ⟨old.retain,old.sub,old.small,E.carve old.disk p,(E.meet old.meet).2.1⟩

variable {p w h k : ℕ} {M : Belt G S p w h k} {m : Marks M R}

/-- In the narrower strip the trace of a strictly intermediate
bar agrees exactly with its original trace. -/
theorem trace_eq (E : Division (torso G ((S \ Z) \ A)) T (d.box X Y) l r i j m.pin (m.trace T))
    (t : ℕ) (it : i < t) (tj : t < j) :
    nodes (m.bar t) ∩ E.B = m.trace T t :=
  Set.Subset.antisymm (Set.inter_subset_inter_right _ E.middle_sub)
    (Set.subset_inter Set.inter_subset_left (E.middle.thread _ it tj).sub)

theorem protected_middle
    (E : Division (torso G ((S \ Z) \ A)) T (d.box X Y) l r i j m.pin (m.trace T)) :
    m.Intact i j (E.center d.W d.N) Z A E.B E.Q E.P.reverse := by
  intro t it tj
  rw [E.trace_eq t it tj,E.fronts]
  exact ⟨E.middle.thread t it tj,E.intact (E.li.trans it) (tj.trans E.jr) it.ne' tj.ne⟩

#print axioms carve
#print axioms insert
#print axioms trace_eq
#print axioms protected_middle

end GNRS.Tiles.Division
