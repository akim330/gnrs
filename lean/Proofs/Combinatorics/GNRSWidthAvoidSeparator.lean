import Proofs.Combinatorics.GNRSWidthAvoidExperiment

/-!
# The separator launch trial on the display

The two cases in `sub:widthsep` of `Papers/gnrs-article.tex` give
the split required by the experiment. In the first case all recorded
points lie outside the bump. In the second, a shortest-path witness
in the current station forces every near anchor to have smaller
launch distance. Pointwise projection handles every far marker.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width.Display
open SimpleGraph Problem Assembly Chop Avoid Metric

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {n k : ℕ} {l : V → V → ℝ}
  {T : Decomposition G n} {a α K : ℝ} {h : V → ℝ} (P : Display T l h k a)
  {B C : Set V} {i : Fin (n+1)} {x : V}

theorem launch (hb : B.Nonempty) :
    let _ := P.metric
    Launch (P.record B) (P.reach B) := by
  let _ := P.metric
  exact ⟨P.record_ne hb, fun _ hp => P.reach_zero hp, fun _ => infDist_nonneg, P.reach_lip B⟩

/-- The parameter `K` here is the diameter comparison constant
called `H₀` in the separator argument. -/
theorem split (hK : 1 ≤ K) (ht : 0 < P.toBag C x) (mon : P.toBag C x ≤ P.toBag B x)
    (hit : ∃ z ∈ C, distance G l x z + P.toBag B z ≤ P.toBag B x)
    (test : P.toBag B x ≤ K*P.toBag C x ∨
      ∃ u ∈ C, P.toBag C x = distance G l x u ∧ ∀ z ∈ C,
        distance G l u z ≤ P.toBag C x / 4 ∨ 10*P.toBag B x < distance G l u z) :
    Split P.D (P.reach B) (P.anchors C) (P.record C) (P.pin C)
      (1/(10*K)) (P.toBag C x) (.inl x) := by
  have den : 0 < 10*K := by linarith only [hK]
  rcases test with close | ⟨u,hu,eq,dich⟩
  · refine ⟨∅, Set.empty_subset _, fun _ h => False.elim h, ?_⟩
    intro y hy _
    obtain ⟨q,hq,le⟩ := P.to_true hy x
    refine lt_of_lt_of_le ?_ ((P.toBag_le x hq).trans le)
    rw [P.reach_true,div_mul_eq_mul_div,one_mul,div_lt_iff₀ den]
    linarith only [close, mul_pos (zero_lt_one.trans_le hK) ht]
  obtain ⟨z,hz,back⟩ := hit
  have uz : distance G l u z ≤ P.toBag C x / 4 := by
    rcases dich z hz with near | far
    · exact near
    have d := P.hl.triangle P.gc u x z
    rw [P.hl.dist_symm P.gc u x] at d
    linarith only [eq,d,back,P.toBag_nonneg B z,ht,mon,far]
  let near := {y | y ∈ C ∧ distance G l u y ≤ P.toBag C x / 4}
  refine ⟨Sum.inl '' near, ?_, ?_, ?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact ⟨y,hy.1,rfl⟩
  · rintro _ ⟨y,hy,rfl⟩
    rw [P.D_true,P.reach_true,P.reach_true]
    have d := P.hl.triangle P.gc y u z
    rw [P.hl.dist_symm P.gc y u] at d
    have lip := P.reach_lip B (.inl y) (.inl z)
    rw [P.reach_true,P.reach_true,P.D_true] at lip
    constructor
    · linarith only [P.hl.triangle P.gc x u y,eq,hy.2]
    · linarith only [d,hy.2,uz,back,P.toBag_le x hz,(abs_le.mp lip).2]
  intro y hy out
  have far : 10*P.toBag B x < distance G l u (P.attach C y) := by
    have mem := (P.attach_mem hy).1
    exact (dich _ mem).resolve_left (fun h => out ⟨_,⟨mem,h⟩,rfl⟩)
  apply lt_of_lt_of_le _ (P.pin_le x hy)
  rw [pin,P.D_true,P.reach_true]
  have d := P.hl.triangle P.gc u x (P.attach C y)
  rw [P.hl.dist_symm P.gc u x] at d
  refine lt_of_le_of_lt (mul_le_of_le_one_left (ht.le.trans mon)
    ((div_le_iff₀ den).mpr (by linarith only [hK] : 1 ≤ 1 * (10*K)))) ?_
  linarith only [d,far,eq,ht,mon]

/-- One separator perturbation trial at a nonempty launch. The success
event at the launch is uniform in the later choice of bump width.
For a later station the gap is proportional to its own distance. -/
theorem separator (hK : 1 ≤ K)
    (cfgL : Parameters k (perScale k a) α 1 (1/2))
    (cfg : Parameters k (perScale k a) (α*radius k*(1/(10*K))/12) 1 (1/4))
    (ha : 0 < α) (small : α ≤ 1) (hb : B.Nonempty) (sub : B ⊆ T.bag i) :
    ∃ Q : Trial (P.X → ℝ), Q.All (Free P.D (P.record B)) ∧
      ∀ h0, Prepared P.D P.H h0 α →
        (∀ x, 0 < P.toBag B x → 1/2 ≤ Q.chance
          (Pass h0 α (P.record B) (.inl x) (cfgL.δ*P.toBag B x))) ∧
        ∀ x C, (∃ j, C ⊆ T.bag j) →
          0 < P.toBag C x → P.toBag C x ≤ P.toBag B x →
          (∃ z ∈ C, distance G l x z + P.toBag B z ≤ P.toBag B x) →
          (P.toBag B x ≤ K*P.toBag C x ∨
            ∃ u ∈ C, P.toBag C x = distance G l x u ∧ ∀ z ∈ C,
              distance G l u z ≤ P.toBag C x / 4 ∨ 10*P.toBag B x < distance G l u z) →
          prob (k+1) * (1/2) ≤ Q.chance
            (Pass h0 α (P.record C) (.inl x) (cfg.δ*P.toBag C x)) := by
  let _ := P.metric
  have den : 0 < 10*K := by linarith only [hK]
  have narrow : 1/(10*K) ≤ 1 := (div_le_iff₀ den).mpr (by linarith only [hK])
  obtain ⟨Q,free,all⟩ := (P.launch hb).experiment (P.station sub) cfgL cfg
    (zero_lt_one.trans_le (cover_pos k)) ha small (by positivity) narrow
    (radius_pos k) (radius_le k) (fun _ hr => P.padded hr)
  refine ⟨Q,free,?_⟩
  intro h0 base
  obtain ⟨own,gap⟩ := all h0 base
  constructor
  · intro x pos
    rw [← P.reach_true] at pos ⊢
    exact own _ pos
  rintro x C ⟨j,subC⟩ ht mon hit test
  refine gap (.inl x) _ _ _ (P.station subC) _ ht ?_ ?_ (P.split hK ht mon hit test)
  · rw [P.reach_true]
    exact mon
  rintro _ ⟨z,_,rfl⟩
  change |h x - h z| ≤ P.D (.inl x) (.inl z)
  rw [P.D_true]
  exact P.lip x z

#print axioms launch
#print axioms split
#print axioms separator

end GNRS.Width.Display
