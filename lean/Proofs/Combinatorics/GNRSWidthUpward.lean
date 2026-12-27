import Proofs.Combinatorics.GNRSWidthStage

/-!
# The upward operations for prepared descendants

An overlap condition uses only the two deterministic interface
traces, so it applies before choosing either random assignment.
Similarly the lift condition involves only the two prescribed
lists, independently of all prior refreshes.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width

open Assembly Finset

variable {V : Type*} {I : Type} [Fintype I] {m : V → ℝ}

namespace Stage

variable [Fintype V] {S R : Stage I V m} {A : I → Law V} {s : Finset I}

/-- Branch data determined before making the draws. -/
def fork (S R : Stage I V m) : Fork I V := ⟨S.region, R.region, S.mark, R.mark⟩

/-- Interface and trace conditions for attaching a prepared child. -/
structure Meets (S R : Stage I V m) : Prop where
  sub : S.region ∩ R.region ⊆ S.face ∩ R.face
  matchTrace : ∀ i, (S.ref i).AgreeOn (R.ref i) (S.region ∩ R.region)

omit [Fintype V] in
theorem Meets.ready (h : S.Meets R) : (fork S R).Ready S.trial R.trial := by
  intro a b i
  refine ⟨S.outer i, R.outer i, ?_, ?_, S.chain a i, R.chain b i⟩
  · intro x hx
    exact ⟨S.inner i (h.sub hx).1, R.inner i (h.sub hx).2⟩
  · exact ((S.trace a i).mono (fun _ hx => (h.sub hx).1)).trans
      ((h.matchTrace i).trans ((R.trace b i).symm.mono (fun _ hx => (h.sub hx).2)))

/-- Glue an independent child assignment, retaining the exposed
interface of the parent side for later siblings. -/
def append (h : S.Meets R) : Stage I V m where
  region := S.region ∪ R.region
  face := S.face
  mark i := S.mark i ∪ R.mark i
  ref := S.ref
  cert := S.cert ∪ R.cert
  trial := (fork S R).glue S.trial R.trial
  inner i := (S.inner i).trans Set.subset_union_left
  outer i := Set.union_subset_union (S.outer i) (R.outer i)
  cert_in := by
    rintro p (hp | hp)
    · exact ⟨.inl (S.cert_in p hp).1, .inl (S.cert_in p hp).2⟩
    · exact ⟨.inr (R.cert_in p hp).1, .inr (R.cert_in p hp).2⟩
  chain j i := h.ready.chains i j
  trace := by
    rintro ⟨a, b⟩ i
    exact ((h.ready.left a b i).mono ((S.inner i).trans (S.outer i))).trans (S.trace a i)
  mean := by
    rintro x (hx | hx)
    · exact (h.ready.on_left hx hx (fun u _ => u)).trans (S.mean _ hx)
    · exact (h.ready.on_right hx hx (fun u _ => u)).trans (R.mean _ hx)
  rising := by
    rintro x y (hp | hp) i
    · exact h.ready.rise_left (S.cert_in _ hp).1 (S.cert_in _ hp).2 (S.rising x y hp i)
    · exact h.ready.rise_right (R.cert_in _ hp).1 (R.cert_in _ hp).2 (R.rising x y hp i)

/-- The deterministic assumptions of a prepared transition. -/
structure CanLift (S : Stage I V m) (s : Finset I) (A : I → Law V) : Prop where
  compare : (pool s A).Below (pool s S.ref) S.face
  rest : ∀ i ∉ s, (S.ref i).AgreeOn (A i) S.face
  ordered : ∀ i ∈ s, Chain (A i) S.face

omit [Fintype V] in
theorem CanLift.compare_all (h : S.CanLift s A) :
    S.trial.All fun B => (pool s A).Below (pool s B) S.face :=
  fun j => incoming_below h.compare (S.trace j)

theorem CanLift.trace (h : S.CanLift s A) (a : S.trial.Ω) (i : I) :
    (replace S.face s A (S.trial.val a) i).AgreeOn (A i) S.face :=
  replace_trace (h.compare_all a) (fun j hj => (S.trace a j).trans (h.rest _ hj)) i

/-- Only selected slots lose their descendant threshold marks.
The station itself is still a chain in every slot. -/
def lift (h : S.CanLift s A) : Stage I V m where
  region := S.region
  face := S.face
  mark i := if i ∈ s then S.face else S.mark i
  ref := A
  cert := S.cert
  trial := S.trial.map (replace S.face s A)
  inner := by
    intro i
    split
    · exact Set.Subset.refl _
    · exact S.inner i
  outer := by
    intro i
    split
    · exact (S.inner i).trans (S.outer i)
    · exact S.outer i
  cert_in := S.cert_in
  chain := by
    intro j i
    change Chain (replace S.face s A (S.trial.val j) i) _
    split
    · rename_i hi
      exact (h.ordered _ hi).transfer (h.trace j i) (Set.Subset.refl _)
    · rename_i hi
      rw [untouched hi]
      exact S.chain j i
  trace := h.trace
  mean x hx := (replace_mean h.compare_all x).trans (S.mean x hx)
  rising := by
    intro x y hp i j
    exact replace_rising (h.compare_all j) (fun k => S.rising x y hp k j) i

#print axioms Meets
#print axioms Meets.ready
#print axioms append
#print axioms CanLift
#print axioms CanLift.compare_all
#print axioms CanLift.trace
#print axioms lift

end Stage
end GNRS.Width
