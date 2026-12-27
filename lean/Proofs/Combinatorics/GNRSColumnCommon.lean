import Proofs.Combinatorics.GNRSColumnLayers

/-!
# A common ancestor formula on the entire ball of short band paths

Work with actual paths of length at most ρ, including the case ρ = 0.
Their prefixes witness membership for all intermediate representatives.
Choose a column of least depth in this set. Every path stays in its
superlevel component. On the next layer the equality collar gives
the same formula and name. These statements are simultaneous for
all assignments of the finite table.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column.Root.Contour.Region
open SimpleGraph Links Interpolation

variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {I : Set ℝ}
  {S : Region D I} {i j : R.Index} {s t r : ℝ}

variable (A : Data S.Point) {n m : ℕ}

/-- All representatives reached by paths costing at most ρ. -/
def ball (x : S.Point) (ρ : ℝ) : Set S.Point :=
  {y | ∃ r ≤ ρ, D.links.Travel I x.col x.ht y.col y.ht r}

variable {x y z : S.Point} {ρ : ℝ}

lemma center (x : S.Point) (hr : 0 ≤ ρ) : x ∈ ball x ρ := ⟨0,hr,.start x.mem⟩

lemma reachable (here : S.Here x.col) (hy : y ∈ ball x ρ) : S.Here y.col := by
  obtain ⟨r,p⟩ := here
  obtain ⟨s,_,q⟩ := hy
  exact ⟨_, ((p.vertical x.mem).join q).vertical S.band.mid⟩

lemma between (hz : z ∈ ball x ρ) (hy : y ∈ ball x ρ) :
    ∃ r ≤ 2*ρ, D.links.Travel I z.col z.ht y.col y.ht r := by
  obtain ⟨r,hr,p⟩ := hz
  obtain ⟨s,hs,q⟩ := hy
  exact ⟨r+s, by linarith only [hr,hs], p.back.join q⟩

/-- Every visit to a column is still within the original radius. -/
lemma in_node (hy : y ∈ ball x ρ) (lev : ∀ z ∈ ball x ρ, t ≤ S.b z.col) :
    y.col ∈ S.node t x.col := by
  obtain ⟨r,hr,p⟩ := hy
  have hh (i : R.Index) (visit : ∃ h a b, h ∈ I ∧ D.links.Travel I x.col x.ht i h a ∧
      D.links.Travel I i h y.col y.ht b ∧ a + b = r) : t ≤ S.b i := by
    obtain ⟨d,a,b,hd,q,w,eq⟩ := visit
    exact lev ⟨i,d,hd⟩ ⟨a,by linarith only [eq,hr,(abs_nonneg _).trans w.height],q⟩
  exact ⟨hh _ (visits p).1, Relation.ReflTransGen.mono
    (fun _ _ e => ⟨hh _ e.1,e.2.1,hh _ e.2.2⟩) _ _ (visits p).2⟩

/-- The minimum depth exists even though the ball can contain
infinitely many representatives. -/
lemma least (x : S.Point) (hr : 0 ≤ ρ) :
    ∃ z ∈ ball x ρ, ∀ y ∈ ball x ρ, depth A z.col ≤ depth A y.col := by
  have ex : ∃ n, ∃ z ∈ ball x ρ, depth A z.col = n := ⟨_, x, center x hr, rfl⟩
  obtain ⟨z,hz,eq⟩ := Nat.find_spec ex
  exact ⟨z,hz,fun y hy => eq.le.trans (Nat.find_min' ex ⟨y,hy,rfl⟩)⟩

variable {A}
lemma consecutive (thin : Thin A) (small : 500*ρ ≤ A.ζ*A.δ)
    (hz : z ∈ ball x ρ) (hy : y ∈ ball x ρ) :
    depth A y.col ≤ depth A z.col + 1 := by
  obtain ⟨r,hr,p⟩ := between hz hy
  have spread : S.b y.col ≤ S.b z.col + r + S.a := S.band.spread p
  by_contra! bad
  have left := (increasing A (show depth A z.col + 1 + 1 ≤ depth A y.col from bad)).trans
    (below A y.col)
  rw [next_threshold, next_threshold] at left
  linarith only [left,spread,above A z.col,hr,thin.width,S.band.pos,small,
    mul_lt_mul_of_pos_right A.small A.pos]

/-- Use the previous formula on all upper representatives, by passing
through an entrance on a path of length at most twice the radius. -/
lemma previous (thin : Thin A) (small : 500*ρ ≤ A.ζ*A.δ)
    (hz : z ∈ ball x ρ) (hy : y ∈ ball x ρ) (here : S.Here y.col)
    (le : depth A z.col ≤ depth A y.col) (hm : 0 < m) (a : Table A m) :
    Q A hm a y = value (chain A hm a y.col) (depth A z.col) y ∧
    pick (chain A hm a y.col) (depth A y.col) y =
      pick (chain A hm a y.col) (depth A z.col) y := by
  unfold Q
  rcases le.eq_or_lt with eq | lt
  · rw [eq]; exact ⟨rfl,rfl⟩
  have eq := le_antisymm (consecutive thin small hz hy) lt
  obtain ⟨r,hr,p⟩ := between hz hy
  have lo : S.b z.col < threshold A (depth A z.col+1) := by
    rw [next_threshold]
    exact above A _
  have hi := below A y.col
  rw [eq] at hi
  obtain ⟨k,hk⟩ := S.entrance z y p here lo hi (thin.positive _)
  rw [eq]
  unfold Thin at thin
  exact collar_name (chain A hm a y.col) (depth A z.col) y k (hk.trans (by linarith only [hr,small,thin,S.band.pos]))


/-- One ancestor, chosen without the noise, works throughout the ball.
All table sizes work with the very same choice of representative. -/
theorem common (thin : Thin A) (here : S.Here x.col) (hr : 0 ≤ ρ)
    (small : 500*ρ ≤ A.ζ*A.δ) :
    ∃ z ∈ ball x ρ, ∀ y ∈ ball x ρ, threshold A (depth A z.col) ≤ S.b y.col ∧
      ∀ {m : ℕ} (hm : 0 < m) (a : Table A m),
      Q A hm a y = value (chain A hm a z.col) (depth A z.col) y ∧
      label A hm a y =
        let d := pick (chain A hm a z.col) (depth A z.col) y
        (d,S.node (threshold A d.1) z.col) := by
  obtain ⟨z,hz,minimal⟩ := least A x hr
  have lev (y) (hy : y ∈ ball x ρ) : threshold A (depth A z.col) ≤ S.b y.col :=
    (increasing A (minimal y hy)).trans (below _ _)
  refine ⟨z,hz,fun y hy => ⟨lev _ hy,fun hm a => ?_⟩⟩
  have same := in_node hy lev
  unfold node at same
  rw [high.eq (in_node hz lev)] at same
  exact represent hm a y same (previous thin small hz hy (reachable here hy) (minimal y hy) hm a)

/-- In particular switches, including zero-length switch chains, have
equal numerical values and equal names, without an exceptional set. -/
theorem switch (thin : Thin A) (here : S.Here x.col) (hy : y ∈ ball x 0)
    (hm : 0 < m) (a : Table A m) :
    Q A hm a x = Q A hm a y ∧ label A hm a x = label A hm a y := by
  obtain ⟨z,_,use⟩ := common thin here (ρ := 0) le_rfl
    (by simpa using mul_nonneg A.slack.le A.pos.le)
  have zero : dist x y = 0 := by
    obtain ⟨r,hr,p⟩ := hy
    exact le_antisymm ((p.bounds S.B).trans hr) dist_nonneg
  obtain ⟨vx,px⟩ := (use x (center x le_rfl)).2 hm a
  obtain ⟨vy,py⟩ := (use y hy).2 hm a
  obtain ⟨v,p⟩ := zero_eq (chain A hm a z.col) (depth A z.col) zero
  dsimp only at px py
  rw [vx,vy,px,py,v,p]
  exact ⟨rfl,rfl⟩

#print axioms center
#print axioms reachable
#print axioms between
#print axioms in_node
#print axioms least
#print axioms consecutive
#print axioms previous
#print axioms common
#print axioms switch
end GNRS.Column.Root.Contour.Region
