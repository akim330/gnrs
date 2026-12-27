import Proofs.Combinatorics.GNRSWidthEstimate

/-!
# Subtree procedures as functions of the incoming list

A procedure accepts any list with its full history bound, along with
a map from geometric reservation names to current physical slots. No
restriction is needed on that map. At each launch we choose outside
the image of the names which must survive, so unrelated reservation
names may harmlessly coincide.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open Assembly Finset Relation

variable {V : Type*} [PseudoMetricSpace V] {A B : Set V} {π : V → V}
  {H R : V → ℝ} {k m r : ℕ} {M β γ : ℝ} {C : Setup k m r M β γ}
variable {T : Room H} {Z : Deck C T} {S : Station dist H R A B π k m M β}
variable [Fintype V] {K : Type} {i j : K} {x y : V} {z : Option V} {s : ℝ}


/-- One procedure with deterministic incoming face and region. -/
structure Plot (K : Type) (C : Setup k m r M β γ) (T : Room H) where
  region : Set V
  face : Set V
  play : Deck C T → (K → C.Index) → Stage C.Index V (Deck.target C T)
  ok : ∀ Z f, (play Z f).Interface region face Z.law

namespace Plot

variable (P : Plot K C T)

/-- An implication for every positive row. -/
def Cert (x y : V) := ∀ Z f, (x,y) ∈ (P.play Z f).cert

/-- For a common-bag test the original threshold integral survives
exactly, before the first refresh on this slot. -/
def Fixed (i : K) (x : V) :=
  ∀ Z f, x ∈ (P.play Z f).mark (f i) ∧
    (P.play Z f).trial.All fun L => (L (f i)).oneMass x = (Z.law (f i)).oneMass x

/-- For the separator test a conditional mean suffices and
survives any number of intervening refreshes. -/
def Soft (i : K) (x : V) :=
  ∀ Z f, x ∈ (P.play Z f).mark (f i) ∧
    Centered (P.play Z f).trial (f i) x ((Z.law (f i)).oneMass x)

/-- Lower bound already obtained, which now passes through
every further preparation and refresh. -/
def Earn (x : V) (z : Option V) (s : ℝ) :=
  Present P.region x z ∧ ∀ Z f, Estimate (P.play Z f).trial x z s

/-- Lower bound conditional on a gap in an incoming reserved slot.
Here `B` is the actual test station, possibly far below launch. -/
def Need (i : K) (B : Set V) (x : V) (z : Option V) :=
  Present P.region x z ∧ ∀ Z f, ∀ d : ℝ, d ≤ T.size →
    Clear (Z.level (f i)) B (Z.level (f i) x) d →
      Estimate (P.play Z f).trial x z (d/2)

/-- Start at a recording bag. -/
def start (K : Type) (C : Setup k m r M β γ) (T : Room H) (B : Set V) : Plot K C T where
  region := B
  face := B
  play Z _ := Z.stage B
  ok _ _ := ⟨rfl,rfl,rfl⟩

theorem start_cert (hx : x ∈ B) (hy : y ∈ B) (rise : γ * dist x y ≤ H y - H x) :
    (start K C T B).Cert x y := fun Z _ => Z.cert hx hy rise

theorem face_fixed (i : K) (hx : x ∈ P.face) : P.Fixed i x := by
  intro Z f
  have h : x ∈ (P.play Z f).face := by rw [(P.ok Z f).face]; exact hx
  refine ⟨(P.play Z f).inner _ h, ?_⟩
  rw [← (P.ok Z f).ref]
  exact (P.play Z f).fixed _ h

variable {P}

theorem Fixed.soft (h : P.Fixed i x) : P.Soft i x :=
  fun Z f => ⟨(h Z f).1, Centered.of_fixed (h Z f).2⟩

theorem Soft.mem (h : P.Soft i x) : x ∈ P.region := by
  let Y := Deck.initial C T
  let f : K → C.Index := fun _ => ⟨0, C.positive⟩
  rw [← (P.ok Y f).region]
  exact (P.play Y f).outer _ (h Y f).1

theorem Fixed.mem (h : P.Fixed i x) : x ∈ P.region := h.soft.mem

/-- Narrow after handling all children and before testing the
incoming station. No assignment or mark changes. -/
def narrow (P : Plot K C T) (sub : B ⊆ P.face) : Plot K C T where
  region := P.region
  face := B
  play Z f := (P.play Z f).narrow (X := B) (by rw [(P.ok Z f).face]; exact sub)
  ok Z f := ⟨(P.ok Z f).region,rfl,(P.ok Z f).ref⟩

#print axioms Plot
#print axioms Cert
#print axioms Fixed
#print axioms Soft
#print axioms Earn
#print axioms Need
#print axioms start
#print axioms start_cert
#print axioms face_fixed
#print axioms Fixed.soft
#print axioms Soft.mem
#print axioms Fixed.mem
#print axioms narrow

end Plot
end GNRS.Width
