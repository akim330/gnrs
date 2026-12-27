import Proofs.Combinatorics.GNRSColumnChartRound

/-!
# Kept main cells on the entire column space

One sampled batch gives a finite set of fresh identifiers, each with
a determined spatial model or height script. The support lies strictly
between the two height boundaries, even when the input table has ties.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column.Root.Contour
open SimpleGraph Interpolation Separation Competition

variable {V I B : Type*} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {J : Set ℝ} {S : Region D J}
  {r κ s low : ℝ} {m : ℕ} {F : Plane (R.Index × ℝ)}
  {A : Valid D κ r false F}

/-- System A has only ordinary identifiers, even after many rebasings. -/
lemma Valid.plain (A : Valid D κ r false F) (x : R.Index × ℝ) :
    (A.model (F.name x)).base.isOrdered = false :=
  Bool.eq_false_iff.mpr fun h => Bool.false_ne_true (A.ordered x h)

namespace Region.MainBatch
variable (M : MainBatch A S B I m low) (hk : 0 < κ) (a : Noises I m)

include M in
lemma closed : IsClosed J := M.band.symm ▸ isClosed_Icc
include M in
lemma interval : Set.OrdConnected J := M.band.symm ▸ Set.ordConnected_Icc

/-- The same independent slots, tagging atoms by the actual cell. -/
def draw (b : B) := (M.slots b).tag (tagged R b)

def round : Round A S B where
  σ := true
  domain b x := x.col ∈ (M.clip b).C
  input b := (M.clip b).offer M.hm (M.draw b) κ low a
  data b := (M.clip b).A
  desc b := (M.clip b).record M.closed M.interval M.hm (M.slots b) a low
    (A.model (M.key b)).offset ((A.model (M.key b)).direction true) κ
  inside b x _ hx := (M.eligible b x hx).2.2.1
  read b x _ hx s := by
    rw [(M.eligible b x hx).2.1]
    exact (M.clip b).realized M.closed M.interval M.hm (M.slots b) a low _ _ hk _ x

/-- The comparison of a cell really is the current raw field. -/
lemma agrees (b : B) (x : S.Point) (hx : x.col ∈ (M.clip b).C) :
    (M.clip b).s x = A.old true (x.col,x.ht) := by
  obtain ⟨_,key,_,eq⟩ := M.eligible b x hx
  rw [Valid.old,Model.ordinary_comparison _ (A.plain _),key,eq]

variable [Fintype B] {x : R.Index × ℝ} {i : B × Branch R}

/-- The actual update on the whole plane, idle off this component. -/
def award := (M.round hk a).award

lemma allowed (win : (M.award hk a).pick x = some i) :
    ((M.award hk a).desc i).Allowed false s x :=
  ((M.round hk a).support win).2.2.2

lemma inside (win : (M.award hk a).pick x = some i) :
    F.common D.links.metric x r :=
  ((M.round hk a).support (s := 0) win).2.2.1

lemma support (hr : 0 < r) (win : (M.award hk a).pick x = some i) :
    S.Here x.1 ∧ x.2 ∈ Set.Ioo low (low + κ*10^6*r) := by
  refine (M.round hk a).open_support ?_ win
  intro b y _ hy edge
  have h := (M.clip b).ends M.hm (M.draw b) hr κ low a y hy edge
  rw [M.agrees b y hy] at h
  exact h.trans (sub_le_self _ (by positivity))

lemma sign (σ : Bool) (x : R.Index × ℝ) :
    withSign ((A.model (F.name x)).direction σ) (F.field x) ≤
    withSign ((A.model (F.name x)).direction σ) ((M.award hk a).signal F κ x) := by
  have h := (M.round hk a).sign hk x
  rw [Model.ordinary_direction _ (A.plain _)] at h ⊢
  exact h

def valid (le : s ≤ r) : Valid D κ s false ((M.award hk a).new A) :=
  (M.round hk a).valid le

#print axioms Valid.plain
#print axioms round
#print axioms agrees
#print axioms award
#print axioms allowed
#print axioms inside
#print axioms support
#print axioms sign
#print axioms valid
end Region.MainBatch
end GNRS.Column.Root.Contour
