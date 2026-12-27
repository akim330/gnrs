import Proofs.Combinatorics.GNRSColumnGeometryContour

/-!
# Intrinsic band distances and their strict sublevels

For the ordered-support construction in `ordered.tex`, fix the source
column a and source height h. A finite cap handles disconnected bands
without making any choices on the other components. The key fact is
connectivity of strict sublevels **at a fixed height**, even though a
witnessing path can travel at many other heights. One can finish
vertically on any visited column within the remaining length budget.

Use only the endpoint heights for the vertical test, since the band is
an interval (and the proof also works for the resulting abstract step
relation for any set I).
-/

noncomputable section
namespace GNRS.Column.Root.Links
open SimpleGraph Problem Relation

variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} (D : R.Links) (I : Set ℝ) (a : R.Index) (h : ℝ)

/-- Paths starting at (a,h), built by appending one segment or switch.
The final real argument is the total vertical travel. -/
inductive Travel : R.Index → ℝ → ℝ → Prop
  | start (ha : h ∈ I) : Travel a h 0
  | vertical {i s t r} : Travel i s r → t ∈ I → Travel i t (r + |t - s|)
  | cross {i j s r} : Travel i s r → D.Switch i j s → Travel j s r

/-- Intrinsic distance capped at B. The inserted value is available
even when no path connects the two points inside the band. -/
def capped (B : ℝ) (i : R.Index) (t : ℝ) : ℝ :=
  sInf (insert B {r | D.Travel I a h i t r})

variable {D I a h} {B : ℝ} {i j : R.Index} {s t r : ℝ}

lemma Travel.height (p : D.Travel I a h i t r) : |t - h| ≤ r := by
  induction p with
  | start => simp
  | @vertical i u t r _ _ ih =>
    exact (abs_sub_le _ u _).trans (by rw [add_comm]; exact add_le_add_left ih _)
  | cross _ _ ih => exact ih

lemma Travel.route (p : D.Travel I a h i t r) : D.Route a h i t r := by
  induction p with
  | start => simpa using Route.line (L := D) a h h
  | vertical _ _ ih => exact ih.chain (.line _ _ _)
  | cross _ sw ih => simpa using ih.chain (.switch sw)

lemma Travel.bounds (p : D.Travel I a h i t r) (B : ℝ) :
    D.capped I a h B i t ≤ r := by
  refine csInf_le ⟨min B |t-h|, ?_⟩ (Set.mem_insert_of_mem _ p)
  rintro z (rfl | hz)
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (Travel.height hz)

lemma capped_le (D : R.Links) (I : Set ℝ) (a : R.Index) (h B : ℝ) (i : R.Index) (t : ℝ) :
    D.capped I a h B i t ≤ B := by
  refine csInf_le ⟨min B |t-h|, ?_⟩ (Set.mem_insert _ _)
  rintro z (rfl | hz)
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (Travel.height hz)

lemma le_capped (cap : s ≤ B) (all : ∀ r, D.Travel I a h i t r → s ≤ r) :
    s ≤ D.capped I a h B i t := by
  refine le_csInf (Set.insert_nonempty _ _) ?_
  rintro z (rfl | hz)
  · exact cap
  · exact all z hz

lemma capped_height : min B |t-h| ≤ D.capped I a h B i t :=
  le_capped (min_le_left _ _) fun _ p => (min_le_right _ _).trans p.height

/-- At each fixed height the source column minimizes the profile. -/
theorem source_min (ha : h ∈ I) (ht : t ∈ I) :
    D.capped I a h B a t ≤ D.capped I a h B i t := by
  refine (le_min (D.capped_le ..) ?_).trans capped_height
  simpa using (Travel.vertical (D := D) (a := a) (.start ha) ht).bounds B

theorem capped_switch (sw : D.Switch i j t) :
    D.capped I a h B i t = D.capped I a h B j t :=
  le_antisymm (le_capped (D.capped_le ..) (fun _ p => (p.cross (D.reverse_switch sw)).bounds B))
    (le_capped (D.capped_le ..) (fun _ p => (p.cross sw).bounds B))

lemma capped_step (ht : t ∈ I) :
    D.capped I a h B i t - |t - s| ≤ D.capped I a h B i s := by
  refine le_capped ((sub_le_self _ (abs_nonneg _)).trans (D.capped_le ..)) fun _ p => ?_
  exact sub_le_iff_le_add.mpr ((p.vertical ht).bounds B)

theorem capped_lip (hs : s ∈ I) (ht : t ∈ I) :
    |D.capped I a h B i t - D.capped I a h B i s| ≤ |t - s| := by
  apply abs_sub_le_iff.mpr
  constructor
  · exact sub_le_comm.mp (capped_step ht)
  · rw [abs_sub_comm t]
    exact sub_le_comm.mp (capped_step hs)

/-- Project a witnessing path to the column graph while testing every
column at the *same* height t. The endpoint height s can differ from t. -/
lemma Travel.sublevel {b : ℝ} (p : D.Travel I a h i s r) (ht : t ∈ I)
    (budget : r + |t - s| < b) (B : ℝ) :
    Separation.Packing.Word (fun i j => ∃ u, D.Switch i j u)
      (fun i => D.capped I a h B i t < b) a i := by
  induction p with
  | start ha =>
    exact ⟨lt_of_le_of_lt ((Travel.vertical (D := D) (a := a) (.start ha) ht).bounds B)
      budget, .refl⟩
  | @vertical i u s r p _ ih =>
    exact ih (by linarith only [budget, abs_sub_le t s u])
  | @cross i j u r p sw ih =>
    have earlier := ih budget
    exact ⟨earlier.1, earlier.2.tail ⟨earlier.finish, ⟨u, sw⟩,
      lt_of_le_of_lt (((p.cross sw).vertical ht).bounds B) budget⟩⟩

/-- Strict inequalities let us choose a short path directly from the
infimum. No choice of shortest paths across components is needed. -/
theorem sublevel {b : ℝ} (ht : t ∈ I) (low : D.capped I a h B i t < b) (cap : b ≤ B) :
    Separation.Packing.Word (fun i j => ∃ u, D.Switch i j u)
      (fun j => D.capped I a h B j t < b) a i := by
  obtain ⟨r, er, hr⟩ := exists_lt_of_csInf_lt (Set.insert_nonempty _ _) low
  rcases er with rfl | path
  · exact (cap.not_gt hr).elim
  · exact Travel.sublevel path ht (by simpa using hr) B

#print axioms Travel.height
#print axioms Travel.route
#print axioms Travel.bounds
#print axioms capped_le
#print axioms le_capped
#print axioms capped_height
#print axioms source_min
#print axioms capped_switch
#print axioms capped_lip
#print axioms Travel.sublevel
#print axioms sublevel

end GNRS.Column.Root.Links
