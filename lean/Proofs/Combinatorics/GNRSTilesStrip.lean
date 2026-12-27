module

public import Proofs.Combinatorics.GNRSTilesCanonical

/-!
# The disk-splitting conclusion at the selected strip

This packages the middle insertion and its two flanking patches
at the level of the strip theorem. The original apex and torso
choices are unchanged. All three supports, the seam paths,
bank interiors and preservation of every intermediate reserve
are recorded by the division itself.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace GNRS.Strip
open SimpleGraph Disc Tiles

universe u
variable {V : Type u} {G : SimpleGraph V}
  {X Y : List V} {S R Z A T : Set V} {d : Corners V} {F : Set (List V)}
  {p w h k l r a b i j : ℕ} {M : Belt G S p w h k} {m : Marks M R}

/-- Select two interior columns, with no new size assumption and
no new deletion. For the exact overlap see Division.one, .two
and .apart. For edge coverage use Division.edges. -/
theorem Insert.tiles [Finite V] (old : Insert G S R Z d A T X Y F)
    (z : Label m l a b r d) (intact : m.Intact a b d Z A T X Y)
    (ai : a < i) (ij : i < j) (jb : j < b) :
    let H := torso G ((S \ Z) \ A)
    ∃ (E : Division H T (d.box X Y) a b i j m.pin (m.trace T)), ∃ F₀ F₁ F₂,
      Disc.Patch H E.A E.leftBox.rim F₀ ∧
      Disc.Patch H E.B E.middleBox.rim F₁ ∧
      Disc.Patch H E.C E.rightBox.rim F₂ ∧
      Label m l i j r (E.center d.W d.N) ∧
      Insert G S R Z (E.center d.W d.N) A E.B E.Q E.P.reverse F₁ ∧
      m.Intact i j (E.center d.W d.N) Z A E.B E.Q E.P.reverse ∧
      E.A ∩ R = E.leftBox.seams ∧ E.B ∩ R = E.middleBox.seams ∧ E.C ∩ R = E.rightBox.seams := by
  obtain ⟨E⟩ := old.division z intact ai ij jb
  obtain ⟨F₀,F₁,F₂,p,q,s⟩ := E.patches
  exact ⟨E,F₀,F₁,F₂,p,q,s,E.label z,E.insert old q,E.protected_middle,E.meet old.meet⟩

end GNRS.Strip
