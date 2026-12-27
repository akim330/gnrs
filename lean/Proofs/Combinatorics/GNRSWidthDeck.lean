import Proofs.Combinatorics.GNRSWidthSetup
import Proofs.Combinatorics.GNRSWidthUpward
import Proofs.Combinatorics.GNRSWidthAvoidField
import Proofs.Combinatorics.GNRSAssemblyList

/-!
# The evolving list of fields and a common sweep cutoff

Fix a scalar bound on both the diameter of the extended space
and all unperturbed levels. The list invariant from assembly
then gives a common cutoff with room for the gap tests under
every possible update history.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open Assembly Finset Relation

variable {V : Type*} [PseudoMetricSpace V] {A B : Set V} {π : V → V}
  {H R : V → ℝ} {k m r : ℕ} {M β γ : ℝ} {C : Setup k m r M β γ}

/-- A common bound chosen once for a whole preparation. -/
structure Room (H : V → ℝ) where
  size : ℝ
  pos : 0 < size
  diam : ∀ x y : V, dist x y ≤ size
  height : ∀ x, |H x| ≤ size

theorem room [Fintype V] (H : V → ℝ) : Nonempty (Room H) := by
  let S := insert 0 ((univ.image fun p : V × V => dist p.1 p.2) ∪ univ.image (fun x => |H x|))
  have zero : 0 ∈ S := mem_insert_self _ _
  let d := S.max' ⟨0, zero⟩
  have bound (x : ℝ) (hx : x ∈ S) : x < d + 1 :=
    (S.le_max' _ hx).trans_lt (lt_add_one _)
  refine ⟨d + 1, bound 0 zero, ?_, ?_⟩
  · intro x y
    exact (bound _ (mem_insert_of_mem (mem_union_left _
      (mem_image_of_mem _ (mem_univ ((x,y) : V × V)))))).le
  · intro x
    exact (bound _ (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ (mem_univ x))))).le

/-- The chosen finite slot type. -/
abbrev Setup.Index (C : Setup k m r M β γ) := Fin C.slots

/-- A list that has arisen from finitely many legal field updates. -/
structure Deck (C : Setup k m r M β γ) (T : Room H) where
  field : C.Index → V → ℝ
  history : ReflTransGen (Slots.Update (4*C.a) (4*C.a*T.size)) 0 field

variable {T : Room H}

namespace Deck

/-- Initial list. -/
def initial (C : Setup k m r M β γ) (T : Room H) : Deck C T := ⟨0, .refl⟩

variable (Z : Deck C T)

/-- The scalar used in a particular slot. -/
def level (i : C.Index) (x : V) : ℝ := H x + Z.field i x

/-- The simultaneous invariant specialized to the chosen amplitude. -/
theorem bounds : (∀ x, ∑ i, Z.field i x = 0) ∧
    (∀ i x, |Z.field i x| ≤ T.size) ∧
    ∀ i x y, |Z.field i x - Z.field i y| ≤ C.ℓ * dist x y := by
  have a := C.amp
  have t := T.pos
  obtain ⟨zero, bound, lip⟩ := Slots.list_bound (by positivity) (by positivity) Z.history
  have num : ((Fintype.card C.Index : ℝ) - 1) * (4*C.a) ≤ C.ℓ := by
    rw [Fintype.card_fin]
    linarith only [C.list, a]
  refine ⟨zero, fun i x => (bound i x).trans ?_, fun i x y => (lip i x y).trans ?_⟩
  · rw [← mul_assoc]
    exact mul_le_of_le_one_left t.le (num.trans C.resolve.unit)
  · exact mul_le_mul_of_nonneg_right num dist_nonneg

theorem level_field (B : Set V) (i : C.Index) : Field B dist H (Z.level i) C.ℓ := by
  intro x _ y _
  simp only [level, add_sub_cancel_left]
  exact Z.bounds.2.2 _ _ _

theorem level_bound (i : C.Index) (x : V) : |Z.level i x| ≤ 2 * T.size := by
  unfold level
  exact (abs_add_le ..).trans (by linarith only [T.height x, Z.bounds.2.1 i x])

variable [Fintype V]

theorem scalar (i : C.Index) : ∃ L : Law V, L.Sweep (4*T.size) (Z.level i) := by
  have t := T.pos
  apply Law.exists_sweep _ (by positivity)
  intro x
  exact abs_le.mp ((Z.level_bound i x).trans (by linarith only [t]))

/-- Choose the full sweep before restricting to any station. -/
def law (i : C.Index) : Law V := Classical.choose (Z.scalar i)

theorem sweep (i : C.Index) : (Z.law i).Sweep (4*T.size) (Z.level i) :=
  Classical.choose_spec (Z.scalar i)

theorem agrees {Y : Deck C T} {i : C.Index} (same : Z.field i = Y.field i) (B : Set V) :
    (Z.law i).AgreeOn (Y.law i) B := by
  apply (sweep_chain (Z.sweep i) B).agree (sweep_chain (Y.sweep i) B)
  · rw [(Z.sweep i).mass, (Y.sweep i).mass]
  · intro x _
    rw [(Z.sweep i).oneMass, (Y.sweep i).oneMass, level, level, same]

/-- The mass target of the ascending assignment. -/
def target (C : Setup k m r M β γ) (T : Room H) (x : V) : ℝ :=
  Fintype.card C.Index * (4 * T.size + H x)

/-- Initialize a recording bag. -/
def stage (B : Set V) : Stage C.Index V (target C T) :=
  Stage.start B Z.law (fun i => sweep_chain (Z.sweep i) B)
    (fun _ _ => Stage.initial_total Z.sweep (Z.bounds.1 _))

theorem cert {x y : V} (hx : x ∈ B) (hy : y ∈ B)
    (rise : γ * dist x y ≤ H y - H x) : (x,y) ∈ (Z.stage B).cert := by
  refine ⟨hx, hy, Stage.initial_rising Z.sweep (fun i => Z.bounds.2.2 i x y) ?_⟩
  exact (mul_le_mul_of_nonneg_right C.small dist_nonneg).trans rise

#print axioms Room
#print axioms room
#print axioms Deck
#print axioms bounds
#print axioms level_field
#print axioms level_bound
#print axioms scalar
#print axioms sweep
#print axioms agrees
#print axioms stage
#print axioms cert

end Deck
end GNRS.Width
