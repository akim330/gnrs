import Proofs.Combinatorics.GNRSRealCrossing

/-!
# Extracting a simple vertex path from a timed geometric walk

Choose the last visit to the starting vertex, then the first subsequent
arrival at a vertex. Compactness of the time interval and finiteness of
the vertex set give both times. This crossing costs no more than its
duration. Recurse on a strictly smaller set of available vertices: the
starting vertex cannot occur again.

The result records actual visits to every point of every edge, each with
enough time left to pay the suffix of the new path. Unlike a comparison
of total lengths alone, this transfers (3) in §2 of
`Research/GNRSChangingLengths.md` even for nonlinear probes.
-/

noncomputable section
namespace GNRS.Trace.Network
open SimpleGraph Set

variable {X V : Type*} [MetricSpace X] {G : SimpleGraph V} (N : Network X V G)
  {v w : V} {P : ℝ → X} {s t : ℝ}

/-- Visit certificates, using the true cost of the *entire* remaining
suffix after each crossing. Include a visit at the final vertex for
the case of a trivial path. -/
def Timed (P : ℝ → X) (s t : ℝ) : {v w : V} → G.Walk v w → Prop
  | v, _, .nil => P t = N.pt v
  | v, _, @Walk.cons _ _ _ u _ _ p =>
    (∀ z ∈ Icc 0 (N.len v u), ∃ r ∈ Icc s t, P r = N.path v u z ∧
      N.len v u - z + Signed.cost N.len p ≤ t - r) ∧ Timed P s t p

/-- Widen the available time interval at its left end. -/
lemma Timed.earlier {N : Network X V G} {p : G.Walk v w} {s' : ℝ}
    (h : N.Timed P s t p) (hs : s' ≤ s) : N.Timed P s' t p := by
  induction p with
  | nil => exact h
  | cons _ _ ih =>
    rw [Timed] at h ⊢
    refine ⟨?_, ih h.2⟩
    intro z hz
    obtain ⟨r, hr, he, hl⟩ := h.1 z hz
    exact ⟨r, ⟨hs.trans hr.1, hr.2⟩, he, hl⟩

/-- The starting time certificate accounts for the full path length. -/
lemma Timed.start {N : Network X V G} {p : G.Walk v w}
    (h : N.Timed P s t p) (hst : s ≤ t) :
    ∃ r ∈ Icc s t, P r = N.pt v ∧ Signed.cost N.len p ≤ t - r := by
  cases p with
  | nil => exact ⟨t, ⟨hst, le_rfl⟩, h, by simp⟩
  | @cons v u w e q =>
    rw [Timed] at h
    obtain ⟨r, hr, he, hl⟩ := h.1 0 ⟨le_rfl, (N.pos _ _ e).le⟩
    rw [N.start _ _ e] at he
    rw [sub_zero] at hl
    exact ⟨r, hr, he, hl⟩

lemma Timed.length_le {N : Network X V G} {p : G.Walk v w}
    (h : N.Timed P s t p) (hst : s ≤ t) : Signed.cost N.len p ≤ t - s := by
  obtain ⟨_, hr, _, hl⟩ := h.start hst
  exact hl.trans (sub_le_sub_left hr.1 _)

/-- Any suffix inherits the same visit certificates. -/
lemma Timed.suffix {N : Network X V G} {u : V} (q : G.Walk v u) {p : G.Walk u w}
    (h : N.Timed P s t (q.append p)) : N.Timed P s t p := by
  induction q with
  | nil => exact h
  | cons _ _ ih =>
    rw [Walk.cons_append, Timed] at h
    exact ih h.2

variable [Finite V]

/-- After the last departure from `v`, stop at the first arrival at a
different vertex. The target `w` guarantees a nonempty arrival set.
All visits to `v` have been eliminated from the remaining interval. -/
lemma last_departure (hst : s ≤ t) (hp : ContinuousOn P (Icc s t))
    (hs : P s = N.pt v) (ht : P t = N.pt w) (hne : v ≠ w) :
    ∃ (a b : ℝ) (u : V), s ≤ a ∧ a < b ∧ b ≤ t ∧ v ≠ u ∧
      P a = N.pt v ∧ P b = N.pt u ∧
      (∀ r ∈ Ioo a b, ∀ z, P r ≠ N.pt z) ∧ (∀ r ∈ Icc b t, P r ≠ N.pt v) := by
  let D := Icc s t ∩ P ⁻¹' {N.pt v}
  have hD : IsCompact D := isCompact_Icc.of_isClosed_subset
    (hp.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨a, ⟨ha, hav⟩, hlast⟩ := hD.exists_isGreatest ⟨s, ⟨le_rfl, hst⟩, hs⟩
  let U := N.pt '' {z : V | v ≠ z}
  have hU : U.Finite := (Set.toFinite _).image _
  let A := Icc a t ∩ P ⁻¹' U
  have hP := hp.mono (Icc_subset_Icc_left ha.1)
  have hA : IsCompact A := isCompact_Icc.of_isClosed_subset
    (hP.preimage_isClosed_of_isClosed isClosed_Icc hU.isClosed) inter_subset_left
  obtain ⟨b, ⟨hb, u, hu, hub⟩, hfirst⟩ :=
    hA.exists_isLeast ⟨t, ⟨ha.2, le_rfl⟩, w, hne, ht.symm⟩
  change P a = N.pt v at hav
  change N.pt u = P b at hub
  have hab : a < b := hb.1.lt_of_ne fun h =>
    hu (N.injective (hav.symm.trans ((congrArg P h).trans hub.symm)))
  refine ⟨a, b, u, ha.1, hab, hb.2, hu, hav, hub.symm, ?_, ?_⟩
  · intro r hr z he
    by_cases heq : v = z
    · subst z
      exact hr.1.not_ge (hlast ⟨⟨ha.1.trans hr.1.le, hr.2.le.trans hb.2⟩, he⟩)
    · exact hr.2.not_ge (hfirst ⟨⟨hr.1.le, hr.2.le.trans hb.2⟩, z, heq, he.symm⟩)
  · intro r hr he
    exact (hab.trans_le hr.1).not_ge (hlast ⟨⟨ha.1.trans (hb.1.trans hr.1), hr.2⟩, he⟩)

omit [Finite V] in
/-- In particular every vertex of the path is visited by the old path. -/
lemma Timed.visit {N : Network X V G} {p : G.Walk v w}
    (h : N.Timed P s t p) (hst : s ≤ t) (u : V) (hu : u ∈ p.support) :
    ∃ r ∈ Icc s t, P r = N.pt u := by
  classical
  have ht : N.Timed P s t ((p.takeUntil u hu).append (p.dropUntil u hu)) := by
    rwa [p.take_spec hu]
  obtain ⟨r, hr, he, _⟩ := (ht.suffix _).start hst
  exact ⟨r, hr, he⟩

/-- The finite induction runs over vertices still available for visits.
After the first retained edge its starting vertex can be erased from
that set. This also ensures the resulting walk is a simple path. -/
theorem timed_path (hg : Geodesic N.Piece) (hN : LipschitzWith 1 N.h)
    (hst : s ≤ t) (hp : LipschitzOnWith 1 P (Icc s t))
    (hs : P s = N.pt v) (ht : P t = N.pt w) :
    ∃ p : G.Walk v w, p.IsPath ∧ N.Timed P s t p := by
  classical
  let _ := Fintype.ofFinite V
  have reduce : ∀ A : Finset V, ∀ (s : ℝ) (v : V), s ≤ t →
      LipschitzOnWith 1 P (Icc s t) → P s = N.pt v →
      (∀ r ∈ Icc s t, ∀ u, P r = N.pt u → u ∈ A) →
      ∃ p : G.Walk v w, p.IsPath ∧ N.Timed P s t p := by
    intro A
    induction A using Finset.strongInductionOn with
    | _ A ih =>
      intro l x hlt hP hx hA
      by_cases he : x = w
      · subst x
        exact ⟨.nil, Walk.IsPath.nil, ht⟩
      obtain ⟨a, b, u, ha, hab, hb, hxu, hax, hbu, hint, hgone⟩ :=
        N.last_departure hlt hP.continuousOn hx ht he
      have hlb := ha.trans hab.le
      have hu' : ∀ r ∈ Icc b t, ∀ z, P r = N.pt z → z ∈ A.erase x := by
        intro r hr z hz
        refine Finset.mem_erase.mpr ⟨fun h => hgone r hr (h ▸ hz), ?_⟩
        exact hA r ⟨hlb.trans hr.1, hr.2⟩ z hz
      have hxA := hA l ⟨le_rfl, hlt⟩ x hx
      obtain ⟨p, hpath, htime⟩ := ih _ (Finset.erase_ssubset hxA) b u hb
        (hP.mono (Icc_subset_Icc_left hlb)) hbu hu'
      obtain ⟨e, hcross⟩ := N.crossing_times hg hN hab (hP.mono (Icc_subset_Icc ha hb))
        hax hbu hxu hint
      refine ⟨.cons e p, (Walk.cons_isPath_iff e p).mpr ⟨hpath, ?_⟩, ?_⟩
      · intro h
        obtain ⟨r, hr, hrx⟩ := htime.visit hb x h
        exact hgone r hr hrx
      · rw [Timed]
        refine ⟨?_, htime.earlier hlb⟩
        intro z hz
        obtain ⟨r, hr, hpr, hlen⟩ := hcross z hz
        refine ⟨r, ⟨ha.trans hr.1, hr.2.trans hb⟩, hpr, ?_⟩
        linarith only [hlen, htime.length_le hb]
  exact reduce Finset.univ s v hst hp hs (fun _ _ _ _ => Finset.mem_univ _)

#print axioms Timed.earlier
#print axioms Timed.start
#print axioms Timed.length_le
#print axioms Timed.suffix
#print axioms last_departure
#print axioms Timed.visit
#print axioms timed_path

end GNRS.Trace.Network
