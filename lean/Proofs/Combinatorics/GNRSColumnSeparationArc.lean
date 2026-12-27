import Proofs.Combinatorics.GNRSColumnSeparationCode
import Proofs.Combinatorics.GNRSColumnSeparationSides
import Proofs.Combinatorics.GNRSColumnChartTransverse

/-!
# Ordered charts and projected short paths

The ordered field has a specified bottom and peak on the actual contour.
Use a positive orientation throughout and negate the field externally if
necessary. The side convention of `Links.Transverse` assigns zero to both
boundary columns. At unused integer ranks, the profile uses the preceding
column. This supplies the ordered profiles needed in `ord:two-side` in
the pinned `ordered.tex`.

The unit used for the discrete traversal argument is one thousandth of
the secondary radius R. Thus the narrow band is at most 1/1000 of a
unit wide, an excursion changes the field by more than 400 units, and its
path length is at most 2000 units.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column.Root.Contour
open SimpleGraph Separation.Packing Separation.Ordered

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {K J : Set ℝ} {a b i j : R.Index}
  {u s t c r : ℝ} {x y : R.Index × ℝ}

/-- Data of the ordered part of an identifier on its old band. The
bottom and peak can coincide, in which case each profile is constant. -/
structure Arc (D : R.Contour) (K : Set ℝ) where
  a : R.Index
  b : R.Index
  field : R.Index → ℝ → ℝ
  slope : ∀ i s t, s ∈ K → t ∈ K → |field i s - field i t| ≤ 4 * |s-t|
  agree : ∀ i j t, t ∈ K → D.links.Switch i j t → field i t = field j t
  bottom : ∀ i t, t ∈ K → field a t ≤ field i t
  ordered : ∀ i j t, t ∈ K → D.Between a b i j → field i t ≤ field j t

namespace Arc
variable (F : Arc D K)

/-- The ordinary-chart branch of a secondary proposal, including the
factor four and an arbitrary additive constant from its fresh noise. -/
def fromSupport (D : R.Contour) (a b : R.Index) (h B c : ℝ) (hh : h ∈ K) : Arc D K where
  a := a
  b := b
  field i t := c + 4 * D.support K a b h B i t
  slope i s t hs ht := by
    rw [add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact mul_le_mul_of_nonneg_left (D.vertical hs ht) (by norm_num)
  agree i j t ht sw := by rw [D.compatible ht sw]
  bottom i t ht := add_le_add_right (mul_le_mul_of_nonneg_left
    (D.bottom hh ht) (by norm_num)) _
  ordered i j t _ hij := add_le_add_right (mul_le_mul_of_nonneg_left
    (D.ordered hij) (by norm_num)) _

/-- Peak rank and boolean side in the rotated order. -/
def peak := D.code F.a F.b

/-- The open arcs use the same signs as in the sweep argument. -/
def transverse : D.links.Transverse K where
  side i := if i = F.a ∨ i = F.b then none else some (side F.peak (D.code F.a i))
  field := F.field
  slope := F.slope
  agree := F.agree

/-- The profile relative to a chosen value c, in units of u. -/
def profile (u c t : ℝ) (n : ℕ) := (F.field (D.decode F.a n) t - c)/u

@[simp] lemma profile_code (i : R.Index) :
    F.profile u c t (D.code F.a i) = (F.field i t - c)/u := by
  simp [profile]

lemma monotone (hu : 0 < u) (ht : t ∈ K) (c : ℝ) :
    Profile F.peak (F.profile u c t) := by
  have inc (n m) (h : D.Between F.a F.b (D.decode F.a n) (D.decode F.a m)) :
      F.profile u c t n ≤ F.profile u c t m :=
    div_le_div_of_nonneg_right (sub_le_sub_right (F.ordered _ _ t ht h) _) hu.le
  constructor
  · intro i j ij jp
    apply inc
    have e := D.decode_mono F.a jp
    rw [peak,D.decode_code] at e
    exact .inl ⟨D.decode_mono F.a ij,e⟩
  · intro i j pi ij
    apply inc
    have e := D.decode_mono F.a pi
    rw [peak,D.decode_code] at e
    exact .inr ⟨e,D.decode_mono F.a ij⟩
  · intro n
    simp only [profile,D.decode_zero]
    exact div_le_div_of_nonneg_right (sub_le_sub_right (F.bottom _ _ ht) _) hu.le

/-- Changing reference height affects every assigned or unassigned
rank by at most four times the height change. -/
lemma transfer (hu : 0 < u) (hs : s ∈ K) (ht : t ∈ K) (c : ℝ) (n : ℕ) :
    |F.profile u c s n - F.profile u c t n| ≤ 4*|s-t|/u := by
  rw [profile,profile,← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hu]
  exact div_le_div_of_nonneg_right (F.slope _ _ _ hs ht) hu.le

/-- Two short paths in the narrow band with the required excursions. -/
structure Rays (J : Set ℝ) (u : ℝ) (x : R.Index × ℝ) : Prop where
  low : ∃ i t r, D.links.Travel J x.1 x.2 i t r ∧ r ≤ 2000*u ∧
    F.field i t < F.field x.1 x.2 - 400*u
  high : ∃ i t r, D.links.Travel J x.1 x.2 i t r ∧ r ≤ 2000*u ∧
    F.field x.1 x.2 + 400*u < F.field i t

end Arc

/-- Columns accessible in at most twice the secondary radius, as ranks
in the order cut at a. Each rank has a genuine path witness. -/
def short (D : R.Contour) (a : R.Index) (J : Set ℝ) (u : ℝ)
    (x : R.Index × ℝ) (n : ℕ) : Prop :=
  ∃ i t r, n = D.code a i ∧ D.links.Travel J x.1 x.2 i t r ∧ r ≤ 2000*u

namespace short

lemma self (hu : 0 < u) (hx : x.2 ∈ J) : D.short a J u x (D.code a x.1) :=
  ⟨x.1,x.2,0,rfl,.start hx,by linarith⟩

lemma path {n : ℕ} (h : D.short a J u x n) :
    Word (D.coded a J) (D.short a J u x) (D.code a x.1) n := by
  obtain ⟨i,t,r,rfl,p,bound⟩ := h
  refine (visits p).map (D.code a) ?_ ?_
  · rintro v w ⟨_,s,hs,sw⟩
    exact ⟨v,w,rfl,rfl,s,hs,sw⟩
  · rintro v ⟨s,b,c,_,pre,post,eq⟩
    exact ⟨v,s,b,rfl,pre,by linarith only [eq,bound,(abs_nonneg _).trans post.height]⟩

/-- The two excursions give connected test sets without taking any
ambient convex hull. Prefixes cannot exceed the given path lengths. -/
theorem joined : Separation.Ordered.Joined (D.coded a J) (D.short a J u x) :=
  fun _ _ p q => ((path p).reverse (fun _ _ e => D.coded_symm a e)).join (path q)

lemma witness (h : D.short a J u x (D.code a i)) :
    ∃ t r, D.links.Travel J x.1 x.2 i t r ∧ r ≤ 2000*u := by
  obtain ⟨j,t,r,eq,p,small⟩ := h
  rw [D.code_inj a eq]
  exact ⟨t,r,p,small⟩

end short

namespace Arc
variable {F : Arc D K}

/-- An actual pair of excursions is enough to build the discrete
test. Transfer to one reference height costs at most 4/1000 unit. -/
theorem Rays.excursion (p : F.Rays J u x) (hu : 0 < u) (sub : J ⊆ K)
    (thin : ∀ h ∈ J, |h-s| ≤ u/1000) (hs : s ∈ J) (near : |F.field x.1 x.2 - c| ≤ u) :
    Excursion (D.coded F.a J) (F.profile u c s) (D.short F.a J u x) (D.code F.a x.1) := by
  obtain ⟨i,t,r,low,bl,drop⟩ := p.low
  obtain ⟨j,h,w,high,bh,rise⟩ := p.high
  have hx := low.back.finish
  have err (i) (v) (hv : v ∈ J) : |F.field i v - F.field i s| ≤ 4*(u/1000) :=
    (F.slope i _ _ (sub hv) (sub hs)).trans (mul_le_mul_of_nonneg_left (thin v hv) (by norm_num))
  obtain ⟨n₁,n₂⟩ := abs_le.mp near
  refine ⟨short.joined,short.self hu hx,?_,⟨D.code F.a i,⟨i,t,r,rfl,low,bl⟩,?_⟩,
    ⟨D.code F.a j,⟨j,h,w,rfl,high,bh⟩,?_⟩⟩
  · rw [profile_code,abs_div,abs_of_pos hu,div_le_iff₀ hu]
    obtain ⟨l,v⟩ := abs_le.mp (err x.1 x.2 hx)
    exact abs_le.mpr ⟨by linarith only [hu,n₁,v],by linarith only [hu,n₂,l]⟩
  · rw [profile_code,div_lt_iff₀ hu]
    linarith only [hu,drop,n₂,(abs_le.mp (err i t low.finish)).1]
  · rw [profile_code,lt_div_iff₀ hu]
    linarith only [hu,rise,n₁,(abs_le.mp (err j h high.finish)).2]

#print axioms fromSupport
#print axioms profile_code
#print axioms monotone
#print axioms transfer
#print axioms short.self
#print axioms short.path
#print axioms short.joined
#print axioms short.witness
#print axioms Rays.excursion

end Arc
end GNRS.Column.Root.Contour
