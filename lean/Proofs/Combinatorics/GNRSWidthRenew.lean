import Proofs.Combinatorics.GNRSWidthGlue

/-!
# Station refreshes for separator tests

An old reservation is eligible through the station where it
retires. A single refresh gives the uniform-offset estimate
simultaneously for every centered marked column in the slot. The
conditional mass identity persists even in that same slot.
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


/-- Refresh the slot assigned to one geometric reservation. -/
def renew (P : Plot K C T) (i : K) : Plot K C T where
  region := P.region
  face := P.face
  play Z f := (P.play Z f).refresh (f i)
  ok Z f := ⟨(P.ok Z f).region, (P.ok Z f).face, (P.ok Z f).ref⟩

theorem renew_passes (P : Plot K C T) (i : K) : P.Passes (P.renew i) := by
  refine ⟨Set.Subset.refl _, fun _ _ h => h, ?_⟩
  exact fun _ _ _ h => ⟨h.1, fun Z f => (h.2 Z f).bind (fresh_conserves _ _ _)⟩

theorem renew_keeps (P : Plot K C T) (i j : K) : P.Keeps (P.renew i) j := by
  refine ⟨fun _ h Z f => ⟨(h Z f).1, (h Z f).2.bind (fresh_preserves _ _ _)⟩, ?_⟩
  exact fun _ _ _ h => ⟨h.1, fun Z f d small clear =>
    (h.2 Z f d small clear).bind (fresh_conserves _ _ _)⟩

/-- The one-column test at the current face. The margin may have
decreased by the movement to a proxy at retirement. -/
theorem renew_need (h : P.Soft i x) : (P.renew i).Need i P.face x none := by
  refine ⟨⟨h.mem, by simp⟩, ?_⟩
  intro Z f d small clear
  let L := P.play Z f
  have target : Target (Z.law (f i)) P.face ((Z.law (f i)).oneMass x) d := by
    rw [(Z.sweep _).oneMass]
    exact clear.target (Z.sweep _) (by linarith only [Z.level_bound (f i) x,small,T.pos])
  apply one_frozen (h Z f).2
  · intro u
    apply (L.chain u (f i)).mono
    exact Set.insert_subset (h Z f).1 (L.inner _)
  · intro u
    have trace := L.trace u (f i)
    rw [show L.ref = Z.law from (P.ok Z f).ref] at trace
    rw [← (P.ok Z f).face] at target
    exact target.transfer trace

/-- Test an entire finite list of reservations. -/
theorem renew_many (P : Plot K C T) (live : Finset K) :
    ∃ Q : Plot K C T, Q.region = P.region ∧ Q.face = P.face ∧ P.Passes Q ∧
      (∀ i, P.Keeps Q i) ∧ ∀ i ∈ live, ∀ x, P.Soft i x → Q.Need i P.face x none := by
  induction live using Finset.induction_on with
  | empty => exact ⟨P,rfl,rfl,.refl P,.refl P, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨Q, region, face, pass, keep, test⟩ := ih
    refine ⟨Q.renew i, region, face, pass.trans (Q.renew_passes i),
      fun j => (keep j).trans (Q.renew_keeps i j), ?_⟩
    intro j hj x hx
    rcases mem_insert.mp hj with rfl | hj
    · rw [← face]
      exact renew_need ((keep _).soft hx)
    · exact (Q.renew_keeps i j).need (test _ hj _ hx)

#print axioms renew
#print axioms renew_passes
#print axioms renew_keeps
#print axioms renew_need
#print axioms renew_many

end Plot
end GNRS.Width
