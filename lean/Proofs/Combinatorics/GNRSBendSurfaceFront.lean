import Proofs.Combinatorics.GNRSBendSurfaceRoutes

/-!
# Extending a partial clique model through one pattern

The previous branches may use several cells in the final
column. The new routes each use just their starting cell in
that column. This permits reuse of the final column even when
the next pattern immediately follows the last endpoint.
-/
noncomputable section
open scoped Classical
namespace GNRS.Bend
open SimpleGraph Grid.Route

universe u
variable {V : Type u} {G : SimpleGraph V} {n p k l t q r s i j a b : ℕ}
  {M N : Family n} {o u v x y c d e z : Fin n} {σ τ : ℕ → ℕ}

namespace Surface

variable {A : Annulus G M q} {Z : Fin p → ℕ} {B : Fin p → Set V}

/-- Each old branch ends in a different row. All columns after
the current one are available for later routes. -/
structure Front (A : Annulus G M q) (o c : Fin n) (Z : Fin p → ℕ)
    (B : Fin p → Set V) : Prop where
  bound : ∀ i, Z i < p
  inj : Function.Injective Z
  conn : ∀ i, (G.induce (B i)).Connected
  dis : ∀ i j, i ≠ j → Disjoint (B i) (B j)
  last : ∀ i, A.cell c (Z i) ⊆ B i
  clear : ∀ i, ∀ ⦃x r⦄, clock o c < clock o x → r ≤ 2*q → Disjoint (B i) (A.cell x r)

namespace Front

theorem start (A : Annulus G M q) (o c : Fin n) (depth : p ≤ 2*q) :
    ∃ B, Front A o c (Fin.val (n:=p)) B := by
  refine ⟨fun i => A.cell c i.val,fun i => i.isLt,Fin.val_injective,
    fun i => A.conn c (i.isLt.le.trans depth),?_,fun _ => Set.Subset.refl _,?_⟩
  · intro i j ne
    exact A.dis (i.isLt.le.trans depth) (j.isLt.le.trans depth) (.inr (Fin.val_injective.ne ne))
  intro i x r h hr
  exact A.dis (i.isLt.le.trans depth) hr (.inl (fun e => h.ne (congrArg (clock o) e)))

theorem fresh (F : Front A o c Z B) (J : Jump M o c d k σ) (hk : k ≤ p) (depth : p ≤ 2*q)
    (i j : Fin p) (ne : i ≠ j) : Disjoint (B i) (tiles A o (J.Uses (Z j))) := by
  apply Set.disjoint_left.mpr
  rintro v e ⟨x,r,h,m⟩
  obtain ⟨lo,_,at_start⟩ := J.span h
  rcases lo.eq_or_lt with eq|lt
  · have eqx := clock_injective o eq
    have eqr := at_start eq.symm
    subst x r
    exact Set.disjoint_left.mp (F.dis i j ne) e (F.last j m)
  exact Set.disjoint_left.mp (F.clear i lt ((J.below h (F.bound j) hk).le.trans depth)) e m

/-- Append all the routes of one jump simultaneously. -/
theorem extend (F : Front A o c Z B) (J : Jump M o c d k σ) (hk : k ≤ p) (depth : p ≤ 2*q) :
    ∃ C, Front A o d (σ ∘ Z) C ∧ B ≤ C := by
  let more (i) := tiles A o (J.Uses (Z i))
  refine ⟨fun i => B i ∪ more i,⟨fun i => J.bounded _ (F.bound i) hk,J.inj.comp F.inj,
    ?_,?_,fun i _ h => .inr ⟨d,σ (Z i),J.finish _,h⟩,?_⟩,fun _ => Set.subset_union_left⟩
  · intro i
    exact overlap A (F.conn i) (J.connected A (F.bound i) hk depth)
      ((F.bound i).le.trans depth) (F.last i) (fun _ h => ⟨c,Z i,J.start _,h⟩)
  · intro i j ne
    exact Set.disjoint_union_left.mpr
      ⟨Set.disjoint_union_right.mpr ⟨F.dis i j ne,F.fresh J hk depth i j ne⟩,
       Set.disjoint_union_right.mpr ⟨(F.fresh J hk depth j i ne.symm).symm,
         J.disjoint A (F.bound i) (F.bound j) (F.inj.ne ne) hk depth⟩⟩
  intro i x r h hr
  refine Set.disjoint_union_left.mpr ⟨F.clear i (J.room.trans h) hr,?_⟩
  apply Set.disjoint_left.mpr
  rintro v ⟨y,s,u,g⟩ m
  have lt := ((J.span u).2.1).trans_lt h
  exact Set.disjoint_left.mp (A.dis ((J.below u (F.bound i) hk).le.trans depth) hr
    (.inl (fun e => lt.ne (congrArg (clock o) e)))) g m

/-- Adjacent rows at the frontier give a contact in the host graph. -/
theorem touch (F : Front A o c Z B) (depth : p ≤ 2*q) (i j : Fin p)
    (h : Z i + 1 = Z j) : Touch G (B i) (B j) := by
  have e := A.vert c ((F.bound i).trans_le depth)
  rw [h] at e
  exact e.mono (F.last i) (F.last j)

#print axioms Front
#print axioms start
#print axioms fresh
#print axioms extend
#print axioms touch

end Front
end Surface
end GNRS.Bend
