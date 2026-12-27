import Proofs.Combinatorics.GNRSWidthPlot

/-!
# What remains true through a transition

The available assertions split into three groups. Recorded
implications and unconditional estimates survive every transition.
Conditional tests survive while the corresponding slot is protected.
Its original integral survives until its first refresh.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open Assembly Finset Relation

variable {V : Type*} [PseudoMetricSpace V] {A B : Set V} {π : V → V}
  {H R : V → ℝ} {k m r : ℕ} {M β γ : ℝ} {C : Setup k m r M β γ}
variable {T : Room H} {Z : Deck C T} {S : Station dist H R A B π k m M β}
variable [Fintype V] {K : Type} {i j : K} {x y : V} {z : Option V} {s : ℝ}

namespace Plot
variable {P Q W : Plot K C T}


/-- All assertions which require no reserved slot. -/
structure Passes (P Q : Plot K C T) : Prop where
  sub : P.region ⊆ Q.region
  cert : ∀ ⦃x y⦄, P.Cert x y → Q.Cert x y
  earn : ∀ ⦃x z s⦄, P.Earn x z s → Q.Earn x z s

/-- Assertions preserved in one slot through refreshes. -/
structure Keeps (P Q : Plot K C T) (i : K) : Prop where
  soft : ∀ ⦃x⦄, P.Soft i x → Q.Soft i x
  need : ∀ ⦃B x z⦄, P.Need i B x z → Q.Need i B x z

/-- Assertions preserved in one slot without any refresh. -/
structure Holds (P Q : Plot K C T) (i : K) : Prop extends P.Keeps Q i where
  fixed : ∀ ⦃x⦄, P.Fixed i x → Q.Fixed i x

/-- When adding an independent branch, estimates also hold in
comparison to any column on the other side. -/
structure Cross (P Q : Plot K C T) (y : V) : Prop where
  earn : ∀ ⦃x s⦄, P.Earn x none s → Q.Earn x (some y) s
  need : ∀ ⦃i B x⦄, P.Need i B x none → Q.Need i B x (some y)

/-- Joining branches retains all old evidence from each one. -/
structure Embeds (P Q : Plot K C T) : Prop extends P.Passes Q where
  holds : ∀ i, P.Holds Q i

theorem Passes.refl (P : Plot K C T) : P.Passes P :=
  ⟨Set.Subset.refl _, fun _ _ h => h, fun _ _ _ h => h⟩

theorem Passes.trans (h : P.Passes Q) (e : Q.Passes W) : P.Passes W :=
  ⟨h.sub.trans e.sub, fun _ _ t => e.cert (h.cert t), fun _ _ _ t => e.earn (h.earn t)⟩

theorem Keeps.refl (P : Plot K C T) (i : K) : P.Keeps P i :=
  ⟨fun _ h => h, fun _ _ _ h => h⟩

theorem Keeps.trans (h : P.Keeps Q i) (e : Q.Keeps W i) : P.Keeps W i :=
  ⟨fun _ t => e.soft (h.soft t), fun _ _ _ t => e.need (h.need t)⟩

theorem Holds.refl (P : Plot K C T) (i : K) : P.Holds P i :=
  ⟨.refl P i, fun _ h => h⟩

theorem Holds.trans (h : P.Holds Q i) (e : Q.Holds W i) : P.Holds W i :=
  ⟨h.toKeeps.trans e.toKeeps, fun _ t => e.fixed (h.fixed t)⟩

theorem Embeds.refl (P : Plot K C T) : P.Embeds P :=
  ⟨.refl P, .refl P⟩

theorem Embeds.trans (h : P.Embeds Q) (e : Q.Embeds W) : P.Embeds W :=
  ⟨h.toPasses.trans e.toPasses, fun i => (h.holds i).trans (e.holds i)⟩

theorem Cross.after (h : P.Cross Q y) (e : Q.Embeds W) : P.Cross W y :=
  ⟨fun _ _ t => e.earn (h.earn t), fun i _ _ t => (e.holds i).need (h.need t)⟩

theorem Cross.before (h : Q.Cross W y) (e : P.Embeds Q) : P.Cross W y :=
  ⟨fun _ _ t => h.earn (e.earn t), fun i _ _ t => h.need ((e.holds i).need t)⟩

theorem narrow_embed (sub : B ⊆ P.face) : P.Embeds (P.narrow sub) := by
  refine ⟨⟨Set.Subset.refl _, fun _ _ h => h, fun _ _ _ h => h⟩, ?_⟩
  exact fun i => ⟨⟨fun _ h => h, fun _ _ _ h => h⟩, fun _ h => h⟩

#print axioms Passes
#print axioms Keeps
#print axioms Holds
#print axioms Cross
#print axioms Embeds
#print axioms Passes.refl
#print axioms Passes.trans
#print axioms Keeps.refl
#print axioms Keeps.trans
#print axioms Holds.refl
#print axioms Holds.trans
#print axioms Embeds.refl
#print axioms Embeds.trans
#print axioms Cross.after
#print axioms Cross.before
#print axioms narrow_embed

end Plot
end GNRS.Width
