import Proofs.Combinatorics.GNRSWidthExtract

/-!
# Local rule of the separator schedule

The exposed face is the launch station. Introduce an intermediate
procedure immediately before the upward lift, after refreshing
all live slots. This includes a refresh of a reservation retiring
at this station, even if it was launched at this very station.
The extra launch refresh in the final step preserves the resulting
uniform-offset estimate.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open Assembly Finset Relation

variable {V : Type*} [PseudoMetricSpace V] {A B : Set V} {π : V → V}
  {H R : V → ℝ} {k m r : ℕ} {M β γ : ℝ} {C : Setup k m r M β γ}
variable {T : Room H} {Z : Deck C T} {S : Station dist H R A B π k m M β}

variable [Fintype V]

namespace Plot

variable {P U Q : Plot ℕ C T} {old : Finset ℕ} {time : ℕ} {F : Trial (V → ℝ)}


/-- The transition from the whole bag through the test face and
back to a procedure accepting the original list. -/
structure Ticket (old : Finset ℕ) (time : ℕ) (B : Set V) (F : Trial (V → ℝ))
    (P U Q : Plot ℕ C T) : Prop where
  before : P.Passes U
  unchanged : ∀ i, P.Keeps U i
  test : ∀ i ∈ insert time old, ∀ x, P.Soft i x → U.Need i B x none
  after : U.Passes Q
  locked : ∀ i ∈ old, U.Keeps Q i
  collect : ∀ {W x z y s p}, U.Need time W x z → |H y - H x| ≤ dist y x →
    0 < s → s ≤ T.size →
    (∀ h0, Prepared dist H h0 C.a → p ≤ F.chance (Pass h0 C.a W y s)) →
    Q.Earn x z (p * (s/2) - dist y x)

theorem ticket (S : Station dist H R A B π k m M β)
    (sub : B ⊆ P.face) (cap : old.card ≤ r) (fresh : time ∉ old)
    (free : F.All (Free dist B)) :
    ∃ U Q : Plot ℕ C T, Q.region = P.region ∧ Q.face = B ∧ Ticket old time B F P U Q := by
  let L := P.narrow sub
  have narrow : P.Embeds L := narrow_embed sub
  obtain ⟨U,region,face,pass,keep,test⟩ := L.renew_many (insert time old)
  have eq : U.face = B := face
  let O : U.Offer time old F :=
    { cap := cap
      fresh := fresh
      anchors := A
      scales := R
      pin := π
      station := by rw [eq]; exact S
      free := by rw [eq]; exact free }
  refine ⟨U,O.launch,region,eq,narrow.toPasses.trans pass,
    fun i => (narrow.holds i).toKeeps.trans (keep i),?_, O.passes,
    fun _ hi => O.keeps hi,?_⟩
  · intro i hi x soft
    exact test i hi x ((narrow.holds i).soft soft)
  · intro W x z y s p need lip pos small chance
    exact O.single need lip pos small chance

#print axioms Ticket
#print axioms ticket

end Plot
end GNRS.Width
