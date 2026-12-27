import Proofs.Combinatorics.GNRSColumnChartBatch

/-!
# The deterministic maximum on one component

Take the maximum in comparison coordinates, keeping the old branch
at ties. Outside the component all identifiers remain unchanged.
Winning records are looked up by group and branch, so no label has
to encode a point or path. A local realization theorem is required
only on the actual domain of each proposal.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column.Root.Contour
open SimpleGraph Interpolation Separation Competition

variable {V B : Type*} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {J : Set ℝ} {S : Region D J}
  {r κ s : ℝ} {can : Bool} {F : Plane (R.Index × ℝ)}
  {A : Valid D κ r can F}

/-- The raw comparison at an arbitrary old representative. -/
def Valid.old (A : Valid D κ r can F) (σ : Bool) (x : R.Index × ℝ) :=
  (A.model (F.name x)).comparison σ x

namespace Region

/-- Output tag of one proposal. The absence of a tag is reserved for
the old branch, including every tie with that branch. -/
def tagged (R : Root G l o) (b : B) (d : Branch R) : Option (B × Branch R) := some (b,d)

/-- A concrete, already sampled family of group proposals on the same
component. Geometry and noise independence will be needed separately. -/
structure Round (A : Valid D κ r can F) (S : Region D J) (B : Type*) where
  σ : Bool
  domain : B → S.Point → Prop
  input : B → S.Point → ℝ × Option (B × Branch R)
  data : B → Data S.Point
  desc : B → Branch R → Record D
  inside : ∀ b (x : S.Point), S.Here x.col → domain b x → F.common D.links.metric (x.col,x.ht) r
  read : ∀ b (x : S.Point), S.Here x.col → domain b x → ∀ s : ℝ,
    Realized (data b) (tagged R b) (desc b) κ (A.model (F.name (x.col,x.ht))).offset
      ((A.model (F.name (x.col,x.ht))).direction σ) can s x (input b x)

namespace Round
variable [Fintype B] (C : Round A S B)

/-- All representatives, including those on the closed band ends. -/
def covers (S : Region D J) (x : R.Index × ℝ) := S.Here x.1 ∧ x.2 ∈ J

def result (x : R.Index × ℝ) : ℝ × Option (B × Branch R) :=
  let old := (A.old C.σ x,none)
  if h : covers S x then
    let w : S.Point := ⟨x.1,x.2,h.2⟩
    peak old (fun b => C.domain b w) (fun b => C.input b w)
  else old

lemma maximum (x : S.Point) (here : S.Here x.col) :
    Maximum (A.old C.σ (x.col,x.ht),none) (fun b => C.domain b x)
      (fun b => C.input b x) (C.result (x.col,x.ht)) := by
  have h : covers S (x.col,x.ht) := ⟨here,x.mem⟩
  simp only [result,dite_eq_left h]
  exact peak_spec ..

lemma base (x : R.Index × ℝ) : A.old C.σ x ≤ (C.result x).1 := by
  by_cases h : covers S x
  · exact (C.maximum ⟨x.1,x.2,h.2⟩ h.1).base
  simp [result,h]

/-- A winning point either kept the old branch, or lies in the group
domain and strictly beats it. -/
lemma wins (x : R.Index × ℝ) :
    C.result x = (A.old C.σ x,none) ∨
      ∃ (b : B) (h : x.2 ∈ J), S.Here x.1 ∧ C.domain b ⟨x.1,x.2,h⟩ ∧
        A.old C.σ x < (C.input b ⟨x.1,x.2,h⟩).1 ∧ C.result x = C.input b ⟨x.1,x.2,h⟩ := by
  by_cases h : covers S x
  · rcases (C.maximum ⟨x.1,x.2,h.2⟩ h.1).wins with e | ⟨b,d,t,e⟩
    · exact .inl e
    exact .inr ⟨b,h.2,h.1,d,t,e⟩
  exact .inl (by simp [result,h])

/-- Every used atom belongs to a fixed finite ensemble per group. -/
lemma finite : (Set.range (fun x => (C.result x).2)).Finite := by
  have bound := (Set.finite_iUnion (fun b =>
    (branches_finite (C.data b)).image (tagged R b))).insert none
  refine bound.subset ?_
  rintro _ ⟨x,rfl⟩
  dsimp only
  rcases C.wins x with e | ⟨b,h,here,dom,_,e⟩
  · rw [e]; exact .inl rfl
  obtain ⟨d,hd,tag,_⟩ := C.read b ⟨x.1,x.2,h⟩ here dom 0
  rw [e,tag]
  exact .inr (Set.mem_iUnion.mpr ⟨b,d,hd,rfl⟩)

/-- All effects on the plane are determined by the actual winning tag. -/
def award : Award D (B × Branch R) where
  pick x := (C.result x).2
  finite := C.finite
  desc i := C.desc i.1 i.2

lemma support {x : R.Index × ℝ} {i : B × Branch R} (win : C.award.pick x = some i) :
    S.Here x.1 ∧ x.2 ∈ J ∧ F.common D.links.metric x r ∧
      (C.award.desc i).Allowed can s x := by
  change (C.result x).2 = some i at win
  rcases C.wins x with e | ⟨b,h,here,dom,_,e⟩
  · rw [e] at win
    contradiction
  obtain ⟨d,_,tag,ok,_⟩ := C.read b ⟨x.1,x.2,h⟩ here dom s
  rw [e,tag] at win
  have eq := Option.some.inj win
  subst i
  exact ⟨here,h,C.inside b _ here dom,ok⟩

/-- The next state has one valid model per new name. -/
def valid (le : s ≤ r) : Valid D κ s can (C.award.new A) :=
  C.award.valid A le (fun _ _ h => (C.support h).2.2.2)

/-- Return to the fixed threshold coordinates. -/
lemma signal (x : R.Index × ℝ) :
    C.award.signal F κ x = physical (A.model (F.name x)).offset
      ((A.model (F.name x)).direction C.σ) κ (C.result x).1 := by
  rcases C.wins x with e | ⟨b,h,here,dom,_,e⟩
  · simp only [Award.signal,award,e,Valid.old,Model.physical_comparison,A.field]
  obtain ⟨d,_,tag,_,read⟩ := C.read b ⟨x.1,x.2,h⟩ here dom 0
  simp only [Award.signal,award,e,tag,tagged]
  exact read

omit [Fintype B] in
lemma old (x : R.Index × ℝ) :
    F.field x = physical (A.model (F.name x)).offset
      ((A.model (F.name x)).direction C.σ) κ (A.old C.σ x) := by
  rw [Valid.old,Model.physical_comparison,A.field]

/-- The displacement is monotone in a direction fixed by the old name. -/
lemma sign (hk : 0 < κ) (x : R.Index × ℝ) :
    withSign ((A.model (F.name x)).direction C.σ) (F.field x) ≤
      withSign ((A.model (F.name x)).direction C.σ) (C.award.signal F κ x) := by
  rw [C.old,C.signal]
  have le := mul_le_mul_of_nonneg_left (C.base x) hk.le
  unfold physical
  cases (A.model (F.name x)).direction C.σ <;> simp [withSign,le]

/-- One bound for each proposal suffices, with no factor for overlap. -/
lemma movement (hr : 0 < r) (hk : 0 < κ) (tiny : κ ≤ 1/10^6)
    (gain : ∀ b (x : S.Point), S.Here x.col → C.domain b x →
      (C.input b x).1 - A.old C.σ (x.col,x.ht) ≤ 4*r) (x : R.Index × ℝ) :
    |C.award.signal F κ x - F.field x| ≤ 4*r/1000000 := by
  rw [C.signal,C.old,physical,physical,withSign_sub,← mul_sub,abs_mul,abs_of_pos hk,
    abs_of_nonneg (sub_nonneg.mpr (C.base x))]
  rcases C.wins x with e | ⟨b,h,here,dom,_,e⟩
  · rw [e,sub_self,mul_zero]; positivity
  have upper := mul_le_mul tiny (gain b _ here dom)
    (by rw [← e]; exact sub_nonneg.mpr (C.base x)) (by norm_num)
  rw [e]
  exact upper.trans (by linarith only)

/-- Endpoints where every available proposal is weakly below the old
comparison cannot write any fresh name, even via a tie. -/
lemma open_support {l u : ℝ}
    (ends : ∀ b (x : S.Point), S.Here x.col → C.domain b x →
      x.ht ≤ l ∨ u ≤ x.ht → (C.input b x).1 ≤ A.old C.σ (x.col,x.ht))
    {x : R.Index × ℝ} {i : B × Branch R} (win : C.award.pick x = some i) :
    S.Here x.1 ∧ x.2 ∈ Set.Ioo l u := by
  change (C.result x).2 = some i at win
  rcases C.wins x with e | ⟨b,h,here,dom,gt,_⟩
  · rw [e] at win
    contradiction
  exact ⟨here,lt_of_not_ge (fun he => gt.not_ge (ends b _ here dom (.inl he))),
    lt_of_not_ge (fun he => gt.not_ge (ends b _ here dom (.inr he)))⟩

#print axioms maximum
#print axioms base
#print axioms wins
#print axioms finite
#print axioms award
#print axioms support
#print axioms valid
#print axioms signal
#print axioms old
#print axioms sign
#print axioms movement
#print axioms open_support
end Round
end Region
end GNRS.Column.Root.Contour
