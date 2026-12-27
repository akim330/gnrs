import Proofs.Combinatorics.GNRSColumnGeometryRoute
import Proofs.Combinatorics.GNRSColumnDirected

/-!
# Components of a measured activity field

The activity after a fixed execution is an increasing family of
measurable sets on each column, with agreement at switches. We
construct the two kinds of `System` in §3.1, with and without the
component refinement of `sets.tex`, lines 149–190.

An active switch can be tested at its greatest switching height
by Mathlib's `IsCompact.exists_isGreatest`. Connectivity is a finite
union of finite intersections, even though switch heights are real.
Both kinds of system then satisfy `System.Linked` by lifting adjacent
vertices to an active common tip.
-/

noncomputable section
namespace GNRS.Column.Root.Links
open SimpleGraph Problem MeasureTheory Relation

variable {V Ω : Type*} [MeasurableSpace Ω] {G : SimpleGraph V} {l : V → V → ℝ}
  {o x y : V} {R : Root G l o} {L : R.Links} {i j : R.Index} {s t a : ℝ}

/-- The sets of active labels at all column points. -/
structure Activity (L : R.Links) (Ω : Type*) [MeasurableSpace Ω] where
  region : R.Index → ℝ → Set Ω
  meas : ∀ i t, MeasurableSet (region i t)
  nested : ∀ i, Monotone (region i)
  agree : ∀ {i j t}, L.Switch i j t → region i t = region j t

namespace Activity
variable (A : Activity L Ω) {ω : Ω}

/-- Adjacency in the graph of active switches. -/
def link (ω : Ω) (i j : R.Index) : Prop := ∃ t, L.Switch i j t ∧ ω ∈ A.region i t

/-- Both directions of a switch have the same activity. -/
theorem reverse_link (h : A.link ω i j) : A.link ω j i := by
  obtain ⟨t, sw, ht⟩ := h
  exact ⟨t, L.reverse_switch sw, (A.agree sw) ▸ ht⟩

/-- Active connectivity is symmetric. -/
theorem reverse_path (h : ReflTransGen (A.link ω) i j) : ReflTransGen (A.link ω) j i := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact ih.head (A.reverse_link e)

/-- If the total length equals the height gain then every segment
ascends, and every switch on a route from an active point is active. -/
theorem climb (r : L.Route i s j t a) (eq : a = t - s) (h : ω ∈ A.region i s) :
    ω ∈ A.region j t ∧ ReflTransGen (A.link ω) i j := by
  induction r with
  | line i s t =>
    exact ⟨A.nested i (sub_nonneg.mp (eq ▸ abs_nonneg _)) h, .refl⟩
  | @switch i j t sw =>
    exact ⟨(A.agree sw) ▸ h, .single ⟨t, sw, h⟩⟩
  | @chain i s j u k t a b p q ih ih' =>
    have hp := (le_abs_self _).trans (L.height_bound p)
    have hq := (le_abs_self _).trans (L.height_bound q)
    obtain ⟨hv, h₁⟩ := ih (by linarith only [eq, hp, hq]) h
    obtain ⟨hw, h₂⟩ := ih' (by linarith only [eq, hp, hq]) hv
    exact ⟨hw, h₁.trans h₂⟩

variable [Fintype V]

/-- A single measurable test suffices for the whole switching set. -/
theorem measurable_link (i j : R.Index) : MeasurableSet {ω | A.link ω i j} := by
  rcases Set.eq_empty_or_nonempty {t | L.Switch i j t} with emp | ne
  · have h : {ω | A.link ω i j} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro ω ⟨t, e, _⟩
      exact (show t ∈ (∅ : Set ℝ) from emp ▸ (show t ∈ {t | L.Switch i j t} from e)).elim
    rw [h]
    exact MeasurableSet.empty
  obtain ⟨t, ht, greatest⟩ := (L.compact_switch i j).exists_isGreatest ne
  have h : {ω | A.link ω i j} = A.region i t := by
    ext ω
    exact ⟨fun ⟨s, hs, hw⟩ => A.nested i (greatest hs) hw, fun hw => ⟨t, ht, hw⟩⟩
  rw [h]
  exact A.meas _ _

/-- Enumerate finite sets of connecting links. The full active link
set itself witnesses the reverse inclusion. -/
theorem measurable_path (i j : R.Index) :
    MeasurableSet {ω | ReflTransGen (A.link ω) i j} := by
  let E := {e : Set (R.Index × R.Index) // ReflTransGen (fun c d => (c,d) ∈ e) i j}
  have eq : {ω | ReflTransGen (A.link ω) i j} =
      ⋃ e : E, ⋂ p : e.val, {ω | A.link ω p.val.1 p.val.2} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · intro h
      exact ⟨⟨{p | A.link ω p.1 p.2}, h⟩, fun p => p.property⟩
    · rintro ⟨e, he⟩
      have sub : (fun c d => (c,d) ∈ e.val) ≤ A.link ω :=
        fun c d h => he ⟨(c,d), h⟩
      exact ReflTransGen.mono sub _ _ e.property
  rw [eq]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun _ => A.measurable_link _ _

/-- Refined systems require active connectivity, unrefined systems
only require both vertices to be active. -/
def system (μ : Measure Ω) (split : Bool) : System V Ω where
  μ := μ
  rel ω x y := ω ∈ A.region (.inl x) (distance G l o x) ∧
    ω ∈ A.region (.inl y) (distance G l o y) ∧
    (split = true → ReflTransGen (A.link ω) (.inl x) (.inl y))
  meas x y := by
    have conn : MeasurableSet {ω | split = true → ReflTransGen (A.link ω) (.inl x) (.inl y)} := by
      cases split
      · simp
      · simpa using A.measurable_path (.inl x) (.inl y)
    exact (A.meas (.inl x) (distance G l o x)).inter
      ((A.meas (.inl y) (distance G l o y)).inter conn)
  symm := fun h => ⟨h.2.1, h.1, fun hs => A.reverse_path (h.2.2 hs)⟩
  trans := fun h k => ⟨h.1, k.2.1, fun hs => (h.2.2 hs).trans (k.2.2 hs)⟩

theorem system_active (μ : Measure Ω) (split : Bool) (ω : Ω) (x : V) :
    (A.system μ split).active ω x ↔ ω ∈ A.region (.inl x) (distance G l o x) :=
  ⟨fun h => h.1, fun h => ⟨h, h, fun _ => .refl⟩⟩

end Activity

variable (L) [Fintype V]

/-- The endpoints of a tree edge share the upper vertex as peak. -/
theorem parent_peak (e : G.Adj x y) (h : R.parent x = y) :
    ∃ c t, L.Route (.inl x) (distance G l o x) c t (t - distance G l o x) ∧
      L.Route (.inl y) (distance G l o y) c t (t - distance G l o y) ∧
      2 * t = l x y + distance G l o x + distance G l o y := by
  have ne : x ≠ o := by
    rintro rfl
    exact e.ne (R.fixed.symm.trans h)
  have eq := (R.step x ne).2
  rw [h] at eq
  refine ⟨.inl x, distance G l o x, ?_, ?_, by linarith only [eq]⟩
  · simpa using Route.line (L := L) (.inl x) (distance G l o x) (distance G l o x)
  · rw [show distance G l o x - distance G l o y = l x y by linarith only [eq]]
    exact L.reverse (L.tree_edge e h)

/-- Both endpoints of any edge ascend to a common point, with the
total travel exactly equal to the prescribed edge length. -/
theorem peak (e : G.Adj x y) :
    ∃ c t, L.Route (.inl x) (distance G l o x) c t (t - distance G l o x) ∧
      L.Route (.inl y) (distance G l o y) c t (t - distance G l o y) ∧
      2 * t = l x y + distance G l o x + distance G l o y := by
  by_cases hx : R.parent x = y
  · exact L.parent_peak e hx
  by_cases hy : R.parent y = x
  · obtain ⟨c, t, py, px, eq⟩ := L.parent_peak e.symm hy
    exact ⟨c, t, px, py, by linarith only [eq, R.lengths.symm x y e]⟩
  let c : R.Index := .inr ⟨⟨(x,y), e⟩, hx, hy⟩
  have sw : L.Route c (R.top c) (R.mate c) (R.top c) 0 := .switch (.inr ⟨rfl, rfl⟩)
  have back := L.rise (R.mate c)
  unfold armLength at back
  rw [R.top_mate] at back
  refine ⟨c, R.top c, L.rise c, ?_, ?_⟩
  · have p := back.chain (L.reverse sw)
    rw [add_zero] at p
    exact p
  · change 2 * ((distance G l o x + distance G l o y + l x y) / 2) = _
    ring

namespace Activity
variable {L} (A : Activity L Ω)

/-- The tip is active whenever either original endpoint is active.
The peak is chosen once for all labels. -/
theorem peak_active (e : G.Adj x y) :
    ∃ c t, A.region (.inl x) (distance G l o x) ⊆ A.region c t ∧
      A.region (.inl y) (distance G l o y) ⊆ A.region c t ∧
      2 * t = l x y + distance G l o x + distance G l o y := by
  obtain ⟨c, t, px, py, eq⟩ := L.peak e
  exact ⟨c, t, fun _ hx => (A.climb px rfl hx).1, fun _ hy => (A.climb py rfl hy).1, eq⟩

/-- Two active adjacent vertices have active paths to the same
column. Hence they agree on component refinement in both systems. -/
theorem linked (μ : Measure Ω) (split : Bool) : (A.system μ split).Linked G := by
  intro ω x y e hx hy
  obtain ⟨c, t, px, py, _⟩ := L.peak e
  have ax := (A.system_active μ split ω x).mp hx
  have ay := (A.system_active μ split ω y).mp hy
  exact ⟨ax, ay, fun _ => (A.climb px rfl ax).2.trans (A.reverse_path (A.climb py rfl ay).2)⟩

#print axioms reverse_link
#print axioms reverse_path
#print axioms climb
#print axioms measurable_link
#print axioms measurable_path
#print axioms system
#print axioms system_active
#print axioms parent_peak
#print axioms peak
#print axioms peak_active
#print axioms linked

end Activity
end GNRS.Column.Root.Links
