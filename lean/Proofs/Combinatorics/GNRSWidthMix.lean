import Proofs.Combinatorics.GNRSWidthLaunch

/-!
# Mixing prepared stages at a common incoming interface

After lifting through the launch station the exposed list is fixed
again. We can average the remaining assignment over the fresh
preparation coefficients right there. A column retains its mark if
it had one for every coefficient choice. Certified implications are
retained by the same intersection rule.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open Assembly Finset

variable {α V : Type*} {I : Type} [Fintype I] {m : V → ℝ}
  {R B : Set V} {A : I → Law V}

namespace Trial

/-- Expose the index when the next choice uses a proof attached
to this particular realization. -/
def indices (Q : Trial α) : Trial Q.Ω where
  Ω := Q.Ω
  finite := Q.finite
  w := Q.w
  pos := Q.pos
  total := Q.total
  val := id

theorem inhabited (Q : Trial α) : Nonempty Q.Ω := by
  by_contra! h
  have bad := Q.total
  simp at bad

theorem chance_pay (Q : Trial α) {p : ℝ} {E : α → Prop} (chance : p ≤ Q.chance E)
    {f : Q.Ω → ℝ} {d a : ℝ} (pos : 0 ≤ d) (base : ∀ i, 0 ≤ f i + a)
    (event : ∀ i, E (Q.val i) → d ≤ f i + a) :
    p*d - a ≤ Q.indices.E f := by
  rw [sub_le_iff_le_add, ← Q.indices.const a, ← Trial.plus]
  refine (mul_le_mul_of_nonneg_right chance pos).trans ?_
  rw [Trial.chance, ← Trial.mul_right]
  change Q.indices.E (fun i => (if E (Q.val i) then 1 else 0) * d) ≤ _
  apply Trial.mono
  intro i
  split
  · rename_i h
    rw [one_mul]
    exact event i h
  · rw [zero_mul]
    exact base i

#print axioms indices
#print axioms inhabited
#print axioms chance_pay

end Trial

namespace Stage

/-- Metadata needing to be the same after each lift. -/
structure Interface (S : Stage I V m) (R B : Set V) (A : I → Law V) : Prop where
  region : S.region = R
  face : S.face = B
  ref : S.ref = A

variable (Q : Trial α) (S : Q.Ω → Stage I V m) (ok : ∀ i, (S i).Interface R B A)

/-- Flatten the preparations and upward draws into one trial. -/
def mix (ok : ∀ i, (S i).Interface R B A) : Stage I V m where
  region := R
  face := B
  mark i := {x | ∀ u, x ∈ (S u).mark i}
  ref := A
  cert := {p | ∀ u, p ∈ (S u).cert}
  trial := Q.indices.bind fun i => (S i).trial
  inner := by
    intro i x hx u
    exact (S u).inner i (by rw [(ok u).face]; exact hx)
  outer := by
    intro i x hx
    obtain ⟨u⟩ := Q.inhabited
    rw [← (ok u).region]
    exact (S u).outer i (hx u)
  cert_in := by
    intro p hp
    obtain ⟨u⟩ := Q.inhabited
    rw [← (ok u).region]
    exact (S u).cert_in p (hp u)
  chain := by
    rintro ⟨u,j⟩ i
    exact ((S u).chain j i).mono (fun _ hx => hx u)
  trace := by
    rintro ⟨u,j⟩ i
    rw [← (ok u).ref, ← (ok u).face]
    exact (S u).trace j i
  mean := by
    intro x hx
    rw [Trial.bind_E]
    apply Trial.eq
    intro u
    exact (S u).mean _ (by rw [(ok u).region]; exact hx)
  rising := by
    rintro x y hp i ⟨u,j⟩
    exact (S u).rising x y (hp u) i j

variable {Q S} {i : I} {x : V} {r : ℝ}

theorem mix_center (h : ∀ u, Centered (S u).trial i x r) :
    Centered (mix Q S ok).trial i x r := by
  intro F free
  dsimp only [mix]
  rw [Trial.bind_E]
  exact Trial.eq _ (fun u => h u F free)

#print axioms Interface
#print axioms mix
#print axioms mix_center

end Stage
end GNRS.Width
