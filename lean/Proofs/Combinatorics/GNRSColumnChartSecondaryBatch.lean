import Proofs.Combinatorics.GNRSColumnChartRound

/-!
# Kept secondary groups on the entire column space

The old cone's ordered support is realized by one actual arc for the
group. When this branch wins, its chart starts with an empty correction
history. Every active group independently records its eligible identifier,
allowing different old charts at distant points in the same component.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column.Root.Contour.Region.SecondaryBatch
open SimpleGraph Interpolation Separation Competition

variable {V I B : Type*} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {J : Set ℝ} {S : Region D J}
  {r κ s low : ℝ} {m : ℕ} {F : Plane (R.Index × ℝ)}
  {A : Valid D κ r true F}
  (M : SecondaryBatch A S B I m low) (hk : 0 < κ) (a : Noises I m)

include M in
lemma closed : IsClosed J := M.band.symm ▸ isClosed_Icc
include M in
lemma interval : Set.OrdConnected J := M.band.symm ▸ Set.ordConnected_Icc

/-- Reserve the ordered offset even when the ordered support is absent. -/
def draw (b : B) := (M.slots b).tag (tagged R b)

/-- One common arc throughout the support, chosen from the exact
original cone, target and band of the old chart. -/
def arc (b : B) := ((A.model (M.key b)).support_arc (M.target b)).choose

lemma support_eq (b : B) (x : S.Point) (here : S.Here x.col) (hx : (M.clip b).domain x)
    (ordinary : (M.clip b).ordinary = true) :
    x.ht ∈ (A.model (M.key b)).band ∧ (M.arc b).field x.col x.ht = 4 * (M.clip b).L x := by
  obtain ⟨name,_,_,_,support⟩ := M.eligible b x here hx
  refine ⟨?_,?_⟩
  · rw [← name]
    exact A.mem (x.col,x.ht)
  · rw [support ordinary]
    exact ((A.model (M.key b)).support_arc (M.target b)).choose_spec (x.col,x.ht)

def round : Round A S B where
  σ := M.σ
  domain b := (M.clip b).domain
  input b := (M.clip b).offer M.hm (M.draw b) κ low a
  data b := (M.clip b).A
  desc b := (M.clip b).record M.closed M.interval
    (A.model (M.key b)).closed (A.model (M.key b)).interval (M.arc b) M.hm (M.slots b) a low
    (A.model (M.key b)).offset ((A.model (M.key b)).direction M.σ) κ
  inside b x h hx := (M.eligible b x h hx).2.1
  read b x h hx s := by
    rw [(M.eligible b x h hx).1]
    exact (M.clip b).realized M.closed M.interval _ _ (M.arc b) M.hm (M.slots b) a low _ _ hk _ x
      (M.support_eq b x h hx)

/-- The group's old comparison equals the field read at this point. -/
lemma agrees (b : B) (x : S.Point) (here : S.Here x.col) (hx : (M.clip b).domain x) :
    (M.clip b).old x = A.old M.σ (x.col,x.ht) := by
  obtain ⟨key,_,eq,_⟩ := M.eligible b x here hx
  rw [Valid.old,key,eq]
variable [Fintype B] {x : R.Index × ℝ} {i : B × Branch R}

/-- The actual update on the whole plane, idle off this component. -/
def award := (M.round hk a).award

lemma allowed (win : (M.award hk a).pick x = some i) :
    ((M.award hk a).desc i).Allowed true s x :=
  ((M.round hk a).support win).2.2.2

lemma inside (win : (M.award hk a).pick x = some i) :
    F.common D.links.metric x r :=
  ((M.round hk a).support (s := 0) win).2.2.1

lemma support (hr : 0 < r) (win : (M.award hk a).pick x = some i) :
    S.Here x.1 ∧ x.2 ∈ Set.Ioo low (low + κ*10^6*r) := by
  refine (M.round hk a).open_support ?_ win
  intro b y here hy edge
  have close := (abs_le.mp (M.eligible b y here hy).2.2.2.1).2
  have h := (M.clip b).ends M.hm (M.draw b) hr κ low a y close edge
  rw [M.agrees b y here hy] at h
  exact h.trans (sub_le_self _ (by positivity))

lemma sign (x : R.Index × ℝ) :
    withSign ((A.model (F.name x)).direction M.σ) (F.field x) ≤
    withSign ((A.model (F.name x)).direction M.σ) ((M.award hk a).signal F κ x) :=
  (M.round hk a).sign hk x

def valid (le : s ≤ r) : Valid D κ s true ((M.award hk a).new A) :=
  (M.round hk a).valid le

#print axioms support_eq
#print axioms round
#print axioms agrees
#print axioms award
#print axioms allowed
#print axioms inside
#print axioms support
#print axioms sign
#print axioms valid
end GNRS.Column.Root.Contour.Region.SecondaryBatch
