import Proofs.Combinatorics.GNRSWidthSeparation

/-!
# Verifying the station contract

At each bag or incoming adhesion, independently choose a true
incidence for every recorded marker. The metric stays the original
pendant metric. These temporary choices give a retraction onto
the true station and need not be consistent between stations.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width.Display
open SimpleGraph Problem Assembly Finset

universe u

variable {V : Type u} {G : SimpleGraph V} {n k : ℕ} {l : V → V → ℝ}
  {T : Decomposition G n} {a : ℝ} {h : V → ℝ} (P : Display T l h k a)

  {B C : Set V} {i : Fin (n+1)} {p : P.X}

theorem record_mono (sub : B ⊆ C) : P.record B ⊆ P.record C := by
  rintro _ ⟨x, hx, h⟩
  exact ⟨x, sub hx, h⟩

/-- Attachment in a particular true station. The off-station value
will never affect the field or projection estimate. -/
def attach (B : Set V) (p : P.X) : V :=
  if hp : p ∈ P.record B then Classical.choose hp else P.foot p

theorem attach_mem (hp : p ∈ P.record B) : P.attach B p ∈ B ∧ P.attach B p ∈ P.cell p := by
  rw [attach, dite_eq_left hp]
  exact Classical.choose_spec hp

/-- Projection in the extended vertex space. -/
def pin (B : Set V) (p : P.X) : P.X := .inl (P.attach B p)

theorem fixes (hp : p ∈ P.anchors B) : P.pin B p = p := by
  obtain ⟨x, hx, rfl⟩ := hp
  exact congrArg Sum.inl (show P.attach B (.inl x) = x from
    (P.attach_mem (P.true_mem.mpr hx)).2)

/-- Both true bags and incoming adhesions obey the same constants. -/
theorem station [Fintype V] (sub : B ⊆ T.bag i) :
    Station P.D P.H P.R (P.anchors B) (P.record B) (P.pin B)
      k (perScale k a) (coverBound k) (unit k a) := by
  refine ⟨?_, P.anchors_sub B, ?_, fun _ => P.fixes, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Set.ncard_image_le B.toFinite).trans ((Set.ncard_le_ncard sub).trans (P.width i))
  · intro p hp
    exact ⟨_, (P.attach_mem hp).1, rfl⟩
  · rintro _ ⟨x, _, rfl⟩
    rfl
  · rintro (x | m) hp ha
    · exact (ha ⟨_, P.true_mem.mp hp, rfl⟩).elim
    · exact ⟨m.val.1, rfl⟩
  · intro p hp q hq
    by_cases e : p = q
    · rw [e, P.D_self, P.D_self]
    · rw [pin, pin, P.D_true]
      exact P.project (P.attach_mem hp).2 (P.attach_mem hq).2 e
  · intro p hp
    exact P.close (P.attach_mem hp).2
  · rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩
    rw [P.D_true]
    exact P.lip x y
  · intro p hp
    exact P.offset (P.attach_mem hp).2
  · intro p hp q hq ne
    exact P.apart (P.record_mono sub hp) (P.record_mono sub hq) ne
  · rintro _ ⟨x, _, rfl⟩ r hr
    apply le_trans _ (P.count x r hr)
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro p ⟨hp, eq, scale⟩
    have e : P.attach B p = x := Sum.inl.inj eq
    exact ⟨e ▸ (P.attach_mem hp).2, scale⟩

#print axioms record_mono
#print axioms attach_mem
#print axioms fixes
#print axioms station

end GNRS.Width.Display
