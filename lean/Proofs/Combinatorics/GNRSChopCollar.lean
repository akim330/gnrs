import Proofs.Combinatorics.GNRSChopRadial

/-!
# Extending a branch across a distance band

An old representative touches the lower side of the band. Extend it
inside a collar of width `6r` to meet both the next required set and
the inner ball below the collar. A *whole* component inside a small
ambient ball suffices. This avoids choosing the first contact among
several enlarged branches.

All lengths use the inherited ambient distance on edges. The ambient
balls are for disjointness only. Accessibility is witnessed by trips
in the current piece, as in the mark argument of §3 of
`Research/GNRSTerminalFlow.md`.
-/

noncomputable section
namespace GNRS.Chop
open SimpleGraph

variable {V : Type*} [MetricSpace V] {G : SimpleGraph V} {U S : Set V}
  {x y z : V} {a r : ℝ}

/-- Two sets touching via an actual edge. -/
def Touch (G : SimpleGraph V) (A B : Set V) : Prop :=
  ∃ x ∈ A, ∃ y ∈ B, G.Adj x y

omit [MetricSpace V] in
lemma Touch.symm {A B : Set V} (h : Touch G A B) : Touch G B A := by
  obtain ⟨v, hv, w, hw, e⟩ := h
  exact ⟨w, hw, v, hv, e.symm⟩

omit [MetricSpace V] in
lemma Touch.mono {A B A' B' : Set V} (h : Touch G A B)
    (ha : A ⊆ A') (hb : B ⊆ B') : Touch G A' B' := by
  obtain ⟨v, hv, w, hw, e⟩ := h
  exact ⟨v, ha hv, w, hb hw, e⟩

namespace Radial

variable (D : Radial G U)

/-- The inner ball will be the one new branch. -/
def inner (a r : ℝ) : Set V := {w ∈ U | D.f w < a - 6 * r}

/-- The collar for a representative `x`. We use the ambient ball here
so that even different rounds refer to the same notion of distance. -/
def collar (a r : ℝ) (x : V) : Set V :=
  {w ∈ U | a - 6 * r ≤ D.f w ∧ D.f w < a ∧ dist x w ≤ 8 * r}

/-- Subtract a little extra width before taking the next access path.
At its end one still lies strictly below the enlarged old branches. -/
lemma inner_mark (short : Short G r) (hr : 0 < r) (ha : 10 * r < a) (acc : Access G U S r)
    (hx : x ∈ D.band a r) :
    ∃ s ∈ D.inner a r, s ∈ S ∧ dist x s ≤ 12 * r := by
  obtain ⟨hxU, lo, hi⟩ := hx
  obtain ⟨q, hq, v, hv, e, hq₀, hv₀, p⟩ :=
    D.seek hxU (show 0 < a - 9 * r by linarith) (by linarith)
  obtain ⟨s, hs, b, hb, t⟩ := acc q hq
  have hu := D.upper t
  have he := D.edge q hq v hv e
  refine ⟨s, ⟨t.dst, ?_⟩, hs, ?_⟩
  · linarith only [hu, hb, he, hv₀, short _ _ e, hr]
  · linarith only [p.chord, t.chord, dist_triangle x q s, hb, hi, hq₀, hr]

/-- The clipped descending path stays in the collar until the step
across its inner boundary. The parameter `b` can specify any
intermediate level in the collar. -/
lemma in_collar {b : ℝ} (hy : D.f y < a) (hxy : dist x y ≤ r)
    (hb : a - 6 * r ≤ b)
    (p : Trip G {w ∈ U | b ≤ D.f w ∧ D.f w ≤ D.f y} y z (D.f y - D.f z)) :
    Trip G (D.collar a r x) y z (D.f y - D.f z) := by
  refine p.restrict ?_
  intro v l q hl
  refine ⟨q.dst.1, hb.trans q.dst.2.1, q.dst.2.2.trans_lt hy, ?_⟩
  linarith only [dist_triangle x y v, hxy, q.chord, hl, p.dst.2.1, hb, hy,
    dist_nonneg (x := x) (y := y)]

/-- One connected piece of the collar joins a given representative
on the frontier to the new branch while containing a point of `S`. -/
lemma extend (short : Short G r) (hr : 0 < r) (ha : 10 * r < a)
    (acc : Access G U S r) (hx : x ∈ D.front a) :
    ∃ C ⊆ D.collar a r x, (G.induce C).Connected ∧ Touch G {x} C ∧
      Touch G C (D.inner a r) ∧ ∃ s ∈ C, s ∈ S := by
  obtain ⟨hxU, hx₀, y, hy, e, hy₀⟩ := hx
  have hxy := short _ _ e
  have hyl : a - r ≤ D.f y := by linarith only [D.edge _ hxU _ hy e, hxy, hx₀]
  have hcy : y ∈ D.collar a r x :=
    ⟨hy, by linarith only [hyl, hr], hy₀, by linarith only [hxy, hr]⟩
  let C := cell G (D.collar a r x) y
  refine ⟨C, cell_sub _ _ _, cell_connected _ hcy, ⟨x, rfl, y, mem_cell G hcy, e⟩, ?_, ?_⟩
  · obtain ⟨u, _, v, hv, f, _, hv₀, p⟩ := D.seek hy
      (show 0 < a - 6 * r by linarith only [hr, ha]) (by linarith only [hyl, hr])
    exact ⟨u, ⟨_, D.in_collar hy₀ hxy le_rfl p⟩, v, ⟨hv, hv₀⟩, f⟩
  · obtain ⟨q, hq, v, hv, f, hq₀, hv₀, p⟩ := D.seek hy
      (show 0 < a - 3 * r by linarith only [hr, ha]) (by linarith only [hyl, hr])
    have hqu : D.f q < a - 2 * r := by
      linarith only [D.edge _ hq _ hv f, short _ _ f, hv₀]
    obtain ⟨s, hs, b, hb, t⟩ := acc q hq
    have t' : Trip G (D.collar a r x) q s b := by
      refine t.restrict ?_
      intro w l u hl
      refine ⟨u.dst, ?_, ?_, ?_⟩
      · linarith only [D.lower u, hq₀, hl, hb, hr]
      · linarith only [D.upper u, hqu, hl, hb, hr]
      · linarith only [dist_triangle x y q, dist_triangle x q w, p.chord, hxy, hq₀,
          u.chord, hl, hb, hy₀, hr]
    have p' := D.in_collar hy₀ hxy (by linarith only [hr]) p
    exact ⟨s, ⟨_, p'.append t'⟩, hs⟩

end Radial

#print axioms Touch.symm
#print axioms Touch.mono
#print axioms Radial.inner_mark
#print axioms Radial.in_collar
#print axioms Radial.extend

end GNRS.Chop
