import Proofs.Combinatorics.GNRSColumnGeometryWall

/-!
# The local contribution at a separator

Start the rotation in each piece at the possible virtual edge to
the other boundary vertex. That edge makes no contribution against
the remaining incidences, by conservation. In the joined graph keep
the same initial position and concatenate the two interior blocks.
The extra term is the determinant of the two flows into those blocks.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column
open SimpleGraph Spin

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {A B C : Set V}
  {x y : V} {c d : V → V → ℤ}

namespace Wall
variable (W : Wall G A C)
include W

lemma unique_other (hx : x ∈ C) {i j : V} (hi : i ∈ C) (hj : j ∈ C)
    (ni : x ≠ i) (nj : x ≠ j) : i = j := by
  rw [W.pair_set hx hi ni] at hj
  exact ((Set.mem_insert_iff.mp hj).resolve_left nj.symm).symm

/-- A cut of each local rotation starting at the shared edge if present. -/
def Leads (D : Rotation (panel G A C)) : Prop :=
  ∀ x ∈ C, ∀ i ∈ C, ∀ j ∉ C, (panel G A C).Adj x i →
    (panel G A C).Adj x j → D.rank x i < D.rank x j

lemma aligned (D : Rotation (panel G A C)) : ∃ E : Rotation (panel G A C), Leads E := by
  let f (x : V) := if h : ∃ i ∈ C, x ≠ i then h.choose else x
  refine ⟨D.shift (fun x => D.rank x (f x)),?_⟩
  intro x hx i hi j hj ei ej
  have eq : f x = i := by
    have h : ∃ i ∈ C, x ≠ i := ⟨i,hi,ei.ne⟩
    unfold f
    rw [dite_eq_left h]
    exact W.unique_other hx h.choose_spec.1 hi h.choose_spec.2 ei.ne
  have le := D.first f x j
  -- Only the incident vertex at x, not the function defining the cuts, is replaced.
  let E := D.shift (fun x => D.rank x (f x))
  change E.rank x (f x) ≤ E.rank x j at le
  rw [eq] at le
  exact lt_of_le_of_ne le (fun h => hj ((E.inj x ei ej h) ▸ hi))

/-- At most one boundary incidence is available. If it comes first
in a balanced row, we can omit it in local pair calculations. -/
lemma erase {c d : V → V → ℤ} (hc : Circulation G c) (hd : Circulation G d)
    (hx : x ∈ C) (r : V → ℕ)
    (before : ∀ i ∈ C, ∀ j ∉ C, G.Adj x i → G.Adj x j → r i < r j) :
    pair r (c x) (d x) = pair r (keep Cᶜ (c x)) (keep Cᶜ (d x)) := by
  have edge {i : V} (h : c x i ≠ 0 ∨ d x i ≠ 0) : G.Adj x i :=
    h.elim (Spin.adj hc) (Spin.adj hd)
  rw [pair_cut _ _ C (hc.balance x) (hd.balance x)
    (fun i hi j hj ci cj => before i hi j hj (edge ci) (edge cj)),
    pair_atom _ _ _ C (fun i hi j hj ci dj =>
      W.unique_other hx hi hj (Spin.adj hc ci).ne (Spin.adj hd dj).ne),zero_add]

lemma project_trim (hx : x ∈ C) (c : V → V → ℤ) :
    keep Cᶜ (projectFlow A C c x) = keep A (c x) := by
  ext i
  by_cases hi : i ∈ C
  · rw [keep_out (show i ∉ Cᶜ from fun h => h hi),keep_out (W.outside hi)]
  · rw [keep_in (show i ∈ Cᶜ from hi),W.boundary hx,keep_out hi]
    simp

lemma panel_pair {D : Rotation (panel G A C)} (lead : Leads D)
    (hc : Circulation G c) (hd : Circulation G d) (hx : x ∈ C) :
    pair (D.rank x) (projectFlow A C c x) (projectFlow A C d x) =
      pair (D.rank x) (keep A (c x)) (keep A (d x)) := by
  have W' : Wall (panel G A C) A C :=
    ⟨W.dis,W.size,fun _ _ _ e => e.2.2.1⟩
  rw [W'.erase (W.project hc) (W.project hd) hx _ (lead x hx),
    W.project_trim hx c,W.project_trim hx d]

end Wall

/-- A separation of the supported graph into two sides. -/
structure Seam (G : SimpleGraph V) (A B C : Set V) : Prop where
  left : Wall G A C
  right : Wall G B C
  dis : Disjoint A B
  full : ∀ ⦃x y⦄, G.Adj x y → x ∈ A ∪ B ∪ C

namespace Seam

/-- Put the boundary first, followed by A and then B. -/
def bundle (A C : Set V) (r s : V → ℕ) :=
  Spin.append C (fun _ => 0) (Spin.append A r s)

/-- Determinant of the two fluxes into the two sides. -/
def delta (A B : Set V) (c d : V → V → ℤ) (x : V) :=
  flux A c x * flux B d x - flux A d x * flux B c x

variable (P : Seam G A B C)
include P

omit [Fintype V] in
lemma flip : Seam G B A C :=
  ⟨P.right,P.left,P.dis.symm,fun _ _ e => by rw [Set.union_comm B A]; exact P.full e⟩

omit [Fintype V] in
lemma next (e : G.Adj x y) (hy : y ∉ C) (ny : y ∉ A) : y ∈ B :=
  ((P.full e.symm).resolve_right hy).resolve_left ny

lemma bundle_inj (D : Rotation (panel G A C)) (E : Rotation (panel G B C)) (hx : x ∈ C) :
    Set.InjOn (bundle A C (D.rank x) (E.rank x)) (G.neighborSet x) := by
  refine append_inj ?_ (append_inj ?_ ?_)
  · rintro i ⟨ei,hi⟩ j ⟨ej,hj⟩ _
    exact P.left.unique_other hx hi hj (show G.Adj x i from ei).ne (show G.Adj x j from ej).ne
  · rintro i ⟨⟨ei,_⟩,hi⟩ j ⟨⟨ej,_⟩,hj⟩
    exact D.inj x (P.left.inside hi (show G.Adj x i from ei).symm).symm
      (P.left.inside hj (show G.Adj x j from ej).symm).symm
  · rintro i ⟨⟨ei,ni⟩,hi⟩ j ⟨⟨ej,nj⟩,hj⟩
    have ii := P.next (show G.Adj x i from ei) ni hi
    have jj := P.next (show G.Adj x j from ej) nj hj
    exact E.inj x (P.right.inside ii (show G.Adj x i from ei).symm).symm
      (P.right.inside jj (show G.Adj x j from ej).symm).symm

/-- Removing the boundary leaves just the two disjoint interiors. -/
lemma trim (hc : Circulation G c) (x : V) :
    keep Cᶜ (c x) = keep A (c x) + keep B (c x) := by
  ext y
  by_cases hy : y ∈ C
  · simp [keep,hy,P.left.outside hy,P.right.outside hy]
  by_cases ha : y ∈ A
  · simp [keep,hy,ha,Set.disjoint_left.mp P.dis ha]
  by_cases hb : y ∈ B
  · simp [keep,hy,ha,hb]
  have off : ¬G.Adj x y := fun e => hb (P.next e hy ha)
  simp [keep,hc.support _ _ off]

lemma bundle_before (r s : V → ℕ) {i j : V} (hi : i ∈ A) (hj : j ∈ B) :
    bundle A C r s i < bundle A C r s j := by
  have ni := Set.disjoint_left.mp P.left.dis hi
  have nj := Set.disjoint_left.mp P.right.dis hj
  have lt := append_lt r s hi (Set.disjoint_left.mp P.dis.symm hj)
  simpa only [bundle, Spin.append,ite_eq_right ni,ite_eq_right nj, add_lt_add_iff_left] using lt

/-- Concatenation preserves the internal comparisons in each block.
Exactly one mixed determinant is left at this vertex. -/
lemma bundle_pair (r s : V → ℕ) (hc : Circulation G c) (hd : Circulation G d) (hx : x ∈ C) :
    pair (bundle A C r s) (c x) (d x) =
      pair r (keep A (c x)) (keep A (d x)) +
      pair s (keep B (c x)) (keep B (d x)) + delta A B c d x := by
  let b := bundle A C r s
  have first (i : V) (hi : i ∈ C) (j : V) (hj : j ∉ C) :
      b i < b j := append_lt _ _ hi hj
  have left : pair b (keep A (c x)) (keep A (d x)) = pair r (keep A (c x)) (keep A (d x)) := by
    refine Spin.congr fun i j ci dj => ?_
    have hi := (keep_ne ci).1
    have hj := (keep_ne dj).1
    exact (append_out _ _ (Set.disjoint_left.mp P.left.dis hi)
      (Set.disjoint_left.mp P.left.dis hj)).trans (append_in _ _ hi hj)
  have right : pair b (keep B (c x)) (keep B (d x)) = pair s (keep B (c x)) (keep B (d x)) := by
    refine Spin.congr fun i j ci dj => ?_
    have hi := (keep_ne ci).1
    have hj := (keep_ne dj).1
    exact (append_out _ _ (Set.disjoint_left.mp P.right.dis hi)
      (Set.disjoint_left.mp P.right.dis hj)).trans
        (append_out _ _ (Set.disjoint_left.mp P.dis.symm hi) (Set.disjoint_left.mp P.dis.symm hj))
  rw [P.left.erase hc hd hx b (fun i hi j hj _ _ => first i hi j hj),P.trim hc,P.trim hd,
    pair_blocks ?_ ?_,left,right]
  · rfl
  · exact fun i j hi hj => P.bundle_before r s (keep_ne hi).1 (keep_ne hj).1
  · exact fun i j hi hj => P.bundle_before r s (keep_ne hi).1 (keep_ne hj).1

end Seam

#print axioms Wall.unique_other
#print axioms Wall.aligned
#print axioms Wall.erase
#print axioms Wall.project_trim
#print axioms Wall.panel_pair
#print axioms Seam.flip
#print axioms Seam.next
#print axioms Seam.bundle_inj
#print axioms Seam.trim
#print axioms Seam.bundle_before
#print axioms Seam.bundle_pair

end GNRS.Column
