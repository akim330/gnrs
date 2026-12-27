import Proofs.Combinatorics.GNRSColumnSeparationActive
import Proofs.Combinatorics.GNRSColumnGeometryGroups

/-!
# Choice of a successful mode at the designated scale

If neither endpoint can use the main alternative, the two actual
descending paths make the pair a witness for both secondary groups.
Use their chosen centers, even if neither endpoint is a center. The
ordered argument then gives an admitted endpoint or a paid increment.
-/

noncomputable section
set_option maxRecDepth 4000
namespace GNRS.Column.Root.Contour.Eligible
open SimpleGraph Problem Links.Schedule

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {F : R.Duo} {r u v : ℝ} {x y : V}
  {I J : Set ℝ} {S T : D.Region I} {U W : D.Region J}
  {A : D.Valid (1/10^70) r false (F 0)} {B : D.Valid (1/10^106) r true (F 1)}
  {n : ℕ} {j : Fin (n+1)}
  (E : D.Eligible F r x y)

include E

/-- The partner test uses its own broad component. Once both tests
succeed, the pair witnesses survival for each endpoint's group. -/
theorem descend_or (A : D.Valid (1/10^70) r false (F 0))
    (sub : J ⊆ I) (hx : (point R x).2 ∈ J) (hy : (point R y).2 ∈ J)
    (large : r < S.B) (room : r < T.B) :
    (¬ Region.Descends r ((oldAt A x).raw ∘ Region.point) (vertex S x (sub hx))) ∨
    (¬ Region.Descends r ((oldAt A y).raw ∘ Region.point) (vertex T y (sub hy))) ∨
    D.Survives F r J S x y A ∧ D.Survives F r J T y x A := by
  by_cases first : Region.Descends r ((oldAt A x).raw ∘ Region.point) (vertex S x (sub hx))
  · right
    by_cases second : Region.Descends r ((oldAt A y).raw ∘ Region.point) (vertex T y (sub hy))
    · rw [E.same_model A] at second
      have survives : D.Survives F r J S x y A :=
        ⟨E,sub,hx,hy,first,second.transfer E.pos large⟩
      exact .inr ⟨survives,survives.reverse.transfer room⟩
    exact .inl second
  exact .inl first

/-- Both cells are padded in the thin radial tiling. The activation
coins and interpolation noises have not yet been drawn. -/
theorem decision (H : Secondary A B S J u v j) (K : Secondary A B T J u v j)
    (hx : (point R x).2 ∈ J) (hy : (point R y).2 ∈ J)
    (first : S.Here (.inl x)) (second : T.Here (.inl y))
    (pad : S.padded (H.layer (.inl x)) (r/10^14) (r/10^14/50) (.inl x))
    (other : T.padded (K.layer (.inl y)) (r/10^14) (r/10^14/50) (.inl y))
    (bx : Region.Plateau r (1/10^70) u (point R x).2)
    (by' : Region.Plateau r (1/10^70) u (point R y).2)
    (nx : Region.Plateau r (1/10^106) v (point R x).2)
    (ny : Region.Plateau r (1/10^106) v (point R y).2)
    (p : H.Component U) (q : K.Component W)
    (here : U.Here (.inl x)) (there : W.Here (.inl y)) :
    (¬ Region.Descends r ((oldAt A x).raw ∘ Region.point) (vertex S x (H.sub hx))) ∨
    (¬ Region.Descends r ((oldAt A y).raw ∘ Region.point) (vertex T y (K.sub hy))) ∨
    (∃ (h : H.Suitable x) (sign : Bool), D.Survives F r J S x y A ∧
      (oldAt B x).Accepts h.group.raw r (vertex U x hx) sign) ∨
    (∃ (h : K.Suitable y) (sign : Bool), D.Survives F r J T y x A ∧
      (oldAt B y).Accepts h.group.raw r (vertex W y hy) sign) ∨
    ∃ sign, D.links.Pays r (1/10^160) F (increment F A B sign).P x y ∧
      D.links.Pays r (1/10^160) F (increment F A B sign).P y x := by
  rcases E.descend_or A H.sub hx hy H.room K.room with l | d | ⟨t,t'⟩
  · exact .inl l
  · exact .inr (.inl d)
  right; right
  have a : H.Suitable x := ⟨first,pad,bx,nx,y,t⟩
  have b : K.Suitable y := ⟨second,other,by',ny,x,t'⟩
  have thin : ∀ z ∈ J, |z - (point R x).2| ≤ r/10^14 :=
    fun z hz => by linarith only [H.short z hz _ hx,E.pos]
  rcases E.alternative A B hx hy p.wide q.wide H.closed' here there thin a.near b.near with
    ⟨sign,ha | hb⟩ | gain
  · exact .inl ⟨a,sign,t,ha⟩
  · exact .inr (.inl ⟨b,sign,t',hb⟩)
  exact .inr (.inr gain)

#print axioms descend_or
#print axioms decision

end GNRS.Column.Root.Contour.Eligible
