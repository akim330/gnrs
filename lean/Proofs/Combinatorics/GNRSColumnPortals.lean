import Proofs.Combinatorics.GNRSColumnRegion
import Proofs.Combinatorics.GNRSColumnBandBall

/-!
# Portal choices for all the superlevel components of a band

Use two slots per node. At depth zero, use the source in both slots.
At later depths the choice depends only on the threshold and connected
set, so changing the representative column preserves a shared prefix.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column.Root.Contour.Region
open SimpleGraph Links Interpolation

variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {I : Set ℝ}
  (S : Region D I) {i j : R.Index} {s t r : ℝ}

/-- Midpoint component of i above the specified threshold. -/
def node (t : ℝ) (i : R.Index) := high (D.bandGraph I) S.b t i

def entry (t : ℝ) (C : Set R.Index) := D.entrances I S.u S.m S.m S.B t C

/-- Choose the same portal pair on the entire component. -/
def Pair (t : ℝ) (C : Set R.Index) (f : Bool → R.Index) :=
  (∀ k, f k ∈ S.entry t C) ∧ ∀ z ∈ S.entry t C, ∃ k, D.Covers I S.m S.a (f k) z

def portals (t : ℝ) (C : Set R.Index) : Bool → R.Index :=
  if t = 0 then fun _ => S.u
  else if h : ∃ f, S.Pair t C f then h.choose else fun _ => S.u

def port (t : ℝ) (i : R.Index) := S.portals t (S.node t i)

lemma valid (h : S.Here i) (hi : t ≤ S.b i) (pos : S.a/2 < t) :
    S.Pair t (S.node t i) (S.port t i) := by
  have enough : t + S.a ≤ S.B := (add_le_add_left hi _).trans (S.cap h).le
  have e : (S.entry t (S.node t i)).Nonempty := by
    obtain ⟨r,p⟩ := h
    exact S.band.entrance_exists pos (fun _ hz => high.level hz)
      (fun _ hz _ edge lev => high.closed hz edge lev) (high.self hi) p
  obtain ⟨x,hx,y,hy,cover⟩ := S.band.two_portals enough
    (high.connected hi) (fun _ hz => high.level hz) e
  have ex : ∃ f, S.Pair t (S.node t i) f := by
    refine ⟨fun k => if k then x else y, ?_, ?_⟩
    · intro k
      cases k
      · exact hy
      · exact hx
    · intro z hz
      rcases cover z hz with c | c
      · exact ⟨true,c⟩
      · exact ⟨false,c⟩
  rw [port, portals, ite_eq_right (show t ≠ 0 by linarith [S.band.pos]), dite_eq_left ex]
  exact ex.choose_spec

/-- The short radial interval also applies to nodes with empty layer. -/
lemma level (h : S.Here i) (hi : t ≤ S.b i) (pos : t = 0 ∨ S.a/2 < t) (k : Bool) :
    t ≤ S.b (S.port t i k) ∧ S.b (S.port t i k) < t + S.a := by
  rcases pos with rfl | pos
  · simp only [port, portals, ↓reduceIte, radial_dist, dist_self, zero_add]
    exact ⟨le_rfl, S.band.pos⟩
  exact S.band.entrance_bounds (C := S.node t i)
    (fun _ hz => high.level hz) ((S.valid h hi pos).1 k)

lemma here_of_low (low : S.b i < S.B) : S.Here i := by
  unfold b radial Links.capped at low
  obtain ⟨r, er, hr⟩ := exists_lt_of_csInf_lt (Set.insert_nonempty _ _) low
  rcases er with eq | p
  · exact (hr.ne eq).elim
  exact ⟨r,p⟩


/-- The last entrance on an almost shortest route leaves at most
b(i) − t + 3a/2 still to pay. The portal adds at most 200a. -/
lemma approach (h : S.Here i) (hi : t ≤ S.b i) (pos : t = 0 ∨ S.a/2 < t) :
    ∃ k, dist (S.mid (S.port t i k)) (S.mid i) ≤ S.b i - t + 202*S.a := by
  rcases pos with rfl | pos
  · refine ⟨false, ?_⟩
    simp only [port, portals, ↓reduceIte, ← radial_dist]
    linarith [S.band.pos]
  obtain ⟨r,p,hr⟩ := S.short_path h
  have outside : S.u ∉ S.node t i := by
    intro hu
    have : t ≤ S.b S.u := high.level hu
    rw [S.radial_dist, dist_self] at this
    linarith [S.band.pos]
  obtain ⟨z,v,visit,_,edge,hz,hv⟩ :=
    (visits p.back).exit (· ∈ S.node t i) (high.self hi) outside
  have ent : z ∈ S.entry t (S.node t i) :=
    ⟨hz,v,edge,lt_of_not_ge fun above => hv (high.closed hz edge above)⟩
  obtain ⟨k,cover⟩ := (S.valid h hi pos).2 z ent
  obtain ⟨d,w,c,hd,pre,post,eq⟩ := visit
  obtain ⟨g,q,hg⟩ := cover d hd
  have height : t ≤ c + |S.m-d| :=
    (show t ≤ S.b z from high.level hz).trans ((post.back.vertical S.band.mid).bounds S.B)
  refine ⟨k, ((q.join pre.back).bounds S.B).trans ?_⟩
  linarith only [height, eq, hg, S.band.width d hd, hr, S.band.pos]

/-- Apply the radial estimate to a child portal. The representative
can change because its ancestor at threshold t is the same set. -/
lemma parent (h : S.Here i) (hi : s ≤ S.b i) (pos : t = 0 ∨ S.a/2 < t)
    (le : t ≤ s) (hs : S.a/2 < s) (j : Bool) :
    (∃ k, dist (S.mid (S.port t i k)) (S.mid (S.port s i j)) ≤ s-t+203*S.a) ∧
    ∀ k, s-t-S.a ≤ dist (S.mid (S.port t i k)) (S.mid (S.port s i j)) := by
  have lm := S.level h hi (.inr hs) j
  have here := S.here_of_low (lm.2.trans_le ((add_le_add_left hi _).trans (S.cap h).le))
  have shared : S.port t i = S.port t (S.port s i j) := by
    exact congrArg (S.portals t) (high.eq (high.mono le ((S.valid h hi hs).1 j).1))
  obtain ⟨k,close⟩ := S.approach here (le.trans lm.1) pos
  constructor
  · rw [shared]
    exact ⟨k, by linarith only [lm.2,close]⟩
  · intro z
    have near := (S.level h (le.trans hi) pos z).2
    rw [S.radial_dist] at near
    have far := lm.1
    rw [S.radial_dist] at far
    linarith only [near,far,dist_triangle (S.mid S.u) (S.mid (S.port t i z))
      (S.mid (S.port s i j))]

/-- Any path crossing the threshold enters through the collar of a
fixed portal. The two endpoints need not have different heights. -/
theorem entrance (x y : S.Point) (p : D.links.Travel I x.col x.ht y.col y.ht r)
    (h : S.Here y.col) (low : S.b x.col < t) (hi : t ≤ S.b y.col) (pos : S.a/2 < t) :
    ∃ k, dist (S.mid (S.port t y.col k)) y ≤ r + 200*S.a := by
  obtain ⟨z,hz,d,hd,w,hw,path⟩ := Band.entry p hi (fun mem => low.not_ge (high.level mem))
  obtain ⟨k,cover⟩ := (S.valid h hi pos).2 z hz
  obtain ⟨c,q,hc⟩ := cover d hd
  exact ⟨k, ((q.join path).bounds S.B).trans (by linarith only [hc,hw])⟩

#print axioms valid
#print axioms level
#print axioms here_of_low
#print axioms approach
#print axioms parent
#print axioms entrance
end GNRS.Column.Root.Contour.Region
