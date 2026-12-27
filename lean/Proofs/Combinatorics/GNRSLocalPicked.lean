import Proofs.Combinatorics.GNRSLocalInput
import Proofs.Combinatorics.GNRSDistances
import Proofs.Combinatorics.GNRSRealSign

/-!
# A local law for the actual signed tests and selected lengths

Specialize §8 of `Research/GNRSChangingLengths.md` to the level list
and centers used in the walk induction. The hypotheses are the local
parameter bounds, the radial input, and the original test witnesses on
the current refinement. Both signs use the very same density and charts.
-/

noncomputable section
namespace GNRS.Changing.Picked
open SimpleGraph Trace RecordBlocks Assembly Problem

variable {X Λ Ω Ψ ι V α : Type*} [MetricSpace X] {G : SimpleGraph V}
  [DecidableEq ι] [Fintype ι] {D : Setup X Λ Ω Ψ ι}
  (A : Picked D) (N : Network X V G)

/-- The remaining scalar choices of §1 used for the local law.
The explicit expression `a / 8 / 8000` is the constant `c₀`. -/
structure LocalBounds (θ : ℝ) : Prop where
  nonneg : 0 ≤ θ
  budget : D.κ ≤ (D.a / 8 / 8000) * θ / 100
  tiny : A.τ ≤ D.κ / 1000
  radius : D.b ≤ 1 / 1000000
  error : A.τ ≤ D.b / 1000
  gap : D.b < (D.a / 8 / 8000) / 1000

variable [Fintype V] {I : Finset α} {j : ℕ} {T : Set V} {x y : α → V} {θ c : ℝ}

omit [DecidableEq ι] [Fintype ι] in
/-- The exact original metric is used in all availability and witness
conditions. -/
lemma exact_dist (hg : Geodesic N.Piece) (v w : V) :
    distance G N.len v w = dist (N.pt v) (N.pt w) := by
  obtain ⟨_, hp, hd⟩ := N.vertex_minimum hg v w
  exact (distance_eq hp).trans hd.symm

/-- The selected weights satisfy all the local hypotheses at a single
signed probe. No compatibility of different lists of successful demands
or of the chosen potentials is required. -/
theorem local_of_probe (gc : G.Connected) (hg : Geodesic N.Piece)
    (bounds : A.LocalBounds θ) (rad : SuffixInput G (D.a / 16) θ c) (hc : 0 ≤ c)
    (o : V) (h : V → ℝ) (sign : N.height = h ∨ N.height = fun v => -h v)
    (f : X → ℝ) (hf : LipschitzWith 1 f)
    (diam : ∀ v ∈ T, ∀ w ∈ T, distance G (A.length N j) v w ≤ D.b * scale j)
    (ends : ∀ i ∈ I, x i ∈ T ∧ y i ∈ T)
    (pos : ∀ i ∈ I, 0 < dist (N.pt (x i)) (N.pt (y i)))
    (av : ∀ i ∈ I, A.Available (N.pt (x i)) (dist (N.pt (x i)) (N.pt (y i))) j)
    (hw : ∀ i ∈ I, ∃ z,
      (∀ t r, r + dist t (N.pt (x i)) ≤ scale j → N.Outside o z t r) ∧
      ∃ p : G.Walk z (x i), N.SuffixBound p (fun v => (2 * N.h v + f v) / 3) D.a
        (D.κ * dist (N.pt (x i)) (N.pt (y i)))) :
    ∃ L : Law V, LocalLaw G T h N.len (A.length N j) I x y (c * (D.a / 8 / 8000) / 3) L := by
  rcases I.eq_empty_or_nonempty with rfl | hI
  · exact ⟨_, local_empty gc _ _ _ _ (A.lengths N j) _ _ _⟩
  obtain ⟨P, hP⟩ := A.potential N gc hg j
  let A₀ : Patch G I := {
    toTight := ⟨gc, N.len, N.height, N.pos, N.tight⟩
    ne := hI
    x := x
    y := y
    m := A.length N j
    hm := A.lengths N j
    short := fun _ _ e => A.short N j e
    P := P
    inc := hP
    f := fun v => f (N.pt v)
    contract := by
      intro v w
      have h := hf.dist_le_mul (N.pt v) (N.pt w)
      rw [Real.dist_eq, NNReal.coe_one, one_mul] at h
      exact ((le_abs_self _).trans h).trans_eq (exact_dist N hg v w).symm
    a := D.a
    a_pos := D.tilt
    a_small := by linarith only [D.tilt_le]
    τ := A.τ
    τ_small := A.tol
    marked := by
      intro i hi v
      simpa only [exact_dist N hg] using A.marked N gc hg (pos i hi) (av i hi) v
    marked_dir := by
      intro i hi v
      simpa only [exact_dist N hg] using A.marked_dir N gc hg (pos i hi) (av i hi) v }
  obtain ⟨i, hi⟩ := hI
  let B : A₀.Zone T := {
    p := x i
    o := o
    R := scale j
    b := D.b
    mem := (ends i hi).1
    scale_pos := scale_pos _
    small := bounds.radius
    tiny := bounds.error
    gap := bounds.gap
    diam := diam
    global := A.estimate N gc hg j }
  have ht : B.Tests D.κ := by
    apply B.tests_of_network N (fun v => (2 * N.h v + f v) / 3) (exact_dist N hg)
      rfl (fun _ => rfl) (fun i hi => (ends i hi).1)
    intro k hk
    have hd : A₀.size k = dist (N.pt (x k)) (N.pt (y k)) := exact_dist N hg _ _
    rw [hd]
    exact hw _ hk
  have hκ : 0 ≤ D.κ := by linarith only [D.transfer, D.b_pos]
  exact B.law rad hc ht bounds.nonneg hκ bounds.budget bounds.tiny ends h sign

/-- The local law for an actual outcome of the joint experiment.
The sign is incorporated before applying (15) and (17), then undone in
the output. The upper metric and orientation use the unsigned network. -/
theorem local_law (gc : G.Connected) (hg : Geodesic N.Piece) (hh : N.h = D.h)
    (bounds : A.LocalBounds θ) (rad : SuffixInput G (D.a / 16) θ c) (hc : 0 ≤ c)
    (o : V) (n : ℕ) (s : ProbeLaw.Sample Ω Ψ ι) (C : Set X)
    (diam : ∀ v ∈ T, ∀ w ∈ T, distance G (A.length N j) v w ≤ D.b * scale j)
    (ends : ∀ i ∈ I, x i ∈ T ∧ y i ∈ T)
    (pos : ∀ i ∈ I, 0 < dist (N.pt (x i)) (N.pt (y i)))
    (av : ∀ i ∈ I, A.Available (N.pt (x i)) (dist (N.pt (x i)) (N.pt (y i))) j)
    (hw : ∀ i ∈ I, ∃ z,
      (∀ t r, r + dist t (N.pt (x i)) ≤ scale j → N.Outside o z t r) ∧
      ∃ p : G.Walk z (x i), N.SuffixBound p ((D.law j n).probe s C) D.a
        (D.κ * dist (N.pt (x i)) (N.pt (y i)))) :
    ∃ L : Law V, LocalLaw G T N.height N.len (A.length N j) I x y
      (c * (D.a / 8 / 8000) / 3) L := by
  let f := ProbeRise.probe (ProbeLaw.cone (D.fine j n) s) C
  have hf : LipschitzWith 1 f :=
    ProbeRise.probe_contraction (ProbeLaw.probe_lipschitz _ _) C
  have he : (D.law j n).probe s C =
      (fun v => (2 * (if s.1 then N.h else -N.h) v + f v) / 3) := by
    rw [hh]
    rfl
  rw [he] at hw
  by_cases hs : s.1 = true
  · rw [ite_eq_left hs] at hw
    exact A.local_of_probe N gc hg bounds rad hc o N.height (.inl rfl)
      f hf diam ends pos av hw
  · rw [ite_eq_right hs] at hw
    refine A.local_of_probe N.neg gc (N.neg_geodesic hg) bounds rad hc o N.height (.inr rfl)
      f hf diam ends pos av ?_
    intro i hi
    obtain ⟨z, hz, p, hp⟩ := hw i hi
    exact ⟨z, hz, p, hp.vertex, hp.edge⟩

#print axioms exact_dist
#print axioms local_of_probe
#print axioms local_law

end GNRS.Changing.Picked
