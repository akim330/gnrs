import Proofs.Combinatorics.GNRSAssemblyCellCenter
import Proofs.Combinatorics.GNRSAssemblyCellDraw
import Proofs.Combinatorics.GNRSAssemblyCoreLaw
import Proofs.Combinatorics.GNRSDrawMixture

/-!
# The local core law from componentwise prescribed heights and padding

In §7 of `Papers/gnrs-article.tex`, mix over the finite family of
padded cells at a piece after the incoming scalar has been determined.
All rows have the same anchor values. The conditional flatness bound
is uniform in the cells. A given pair only needs the successful rows
for its lower bound, but the law being averaged is common to all
pairs. The resulting scalar feeds the recursive proposal construction.
-/

noncomputable section
namespace GNRS.Assembly.Core
open SimpleGraph Problem Cells Finset Metric
open scoped Classical

variable {V W ι : Type*} {H : SimpleGraph W} {f : W → V} {u : V → ℝ}
  {Q : Set V} {D α π β δ : ℝ}

section
variable [MetricSpace V]

/-- Independently sample the cells of one partition. Directed drop
mass and symmetric disagreement on each individual cell survive. -/
lemma joint_bits [Fintype ι] (P : Family V ι)
    (each : ∀ j, ∃ M : Law V, M.mass = 1 ∧ Marked H f dist (P.cell j) (P.size j) β δ u M) :
    ∃ L : Law V, L.mass = 1 ∧
      ∀ j, Marked H f dist (P.cell j) (P.size j) β δ u L := by
  choose M mass mark using each
  obtain ⟨L,one,keep⟩ := Extend.joint_all P M mass
  refine ⟨L,one,?_⟩
  intro j x hx y hy
  obtain ⟨drop,cost⟩ := keep j _ hx _ hy
  rw [cost,drop]
  exact mark j x hx y hy

/-- An anchor cannot be covered. At any covered point the cap is at
most the distance to any fixed anchor. This also bounds rows at
vertices outside the current bag. -/
lemma weight_bounds (P : Family V ι) (ne : Q.Nonempty)
    (far : ∀ j, ∀ x ∈ P.cell j, P.size j < infDist x Q)
    (diam : ∀ x y : V, dist x y ≤ D) :
    (∀ x ∈ Q, P.weight x = 0) ∧ ∀ x, P.weight x ≤ D := by
  obtain ⟨z,hz⟩ := ne
  constructor
  · intro x hx
    apply P.outside
    intro j hj
    have h := far j x hj
    rw [infDist_zero_of_mem hx] at h
    exact (P.pos j).asymm h
  intro x
  by_cases yes : ∃ j, x ∈ P.cell j
  · obtain ⟨j,hj⟩ := yes
    exact (P.le_size hj).trans ((far j x hj).le.trans
      ((infDist_le_dist_of_mem hz).trans (diam x z)))
  rw [P.outside (not_exists.mp yes)]
  exact dist_nonneg.trans (diam x z)

/-- The scale retained before the final loss of two times the slot count. -/
def scalarFactor (α π β δ : ℝ) := π/2 * cellFactor α β δ

lemma scalarFactor_pos (ha : 0 < α) (hp : 0 < π) (hb : 0 < β) (hd : 0 < δ) :
    0 < scalarFactor α π β δ := mul_pos (by positivity) (cellFactor_pos ha hb hd)


/-- Average the conditional centered fields. The law may depend on
the prescribed scalar, but every test is performed on this same law. -/
theorem mix_cells {Ω : Type} [Fintype Ω] (w : Ω → ℝ)
    (nn : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1) (P : Ω → Family V ι)
    (ne : Q.Nonempty) (diam : ∀ x y : V, dist x y ≤ D)
    (ha : 0 < α) (hb : 0 < β) (hd : 0 < δ) (hs : δ ≤ 1)
    (far : ∀ i j, ∀ x ∈ (P i).cell j, (P i).size j < infDist x Q)
    (good : ∀ x y, 0 < dist x y → dist x y ≤ α/576 * infDist y Q →
      ∃ S : Finset Ω, π/2 ≤ ∑ i ∈ S, w i ∧
        ∀ i ∈ S, ∃ j, x ∈ (P i).cell j ∧ y ∈ (P i).cell j ∧
          α * (P i).size j ≤ (P i).weight y ∧ dist x y ≤ α * (P i).size j / 12)
    (L : Ω → Law V) (one : ∀ i, (L i).mass = 1)
    (mark : ∀ i j, Marked H f dist ((P i).cell j) ((P i).size j) β δ u (L i)) :
    ∃ Y, Scalar H f Q u D δ α (scalarFactor α π β δ) Y := by
  let X (i) := center (P i) (L i) (one i) δ
  have weight (i) := weight_bounds (P i) ne (far i) diam
  obtain ⟨Y,mean,spread,rows⟩ := Draw.mixture univ w (fun i _ => nn i) mass X
  refine ⟨Y,?_,?_,?_,?_,?_⟩
  · intro x
    simp only [mean,X,centered,mul_zero,sum_const_zero]
  · intro r x hx
    obtain ⟨i,_,s,eq⟩ := rows r
    have e := point_bound (P i) (L i) (one i) hd hs s x
    rw [(weight i).1 x hx] at e
    rw [eq]
    exact abs_nonpos_iff.mp e
  · intro r x
    obtain ⟨i,_,s,eq⟩ := rows r
    rw [eq]
    exact (point_bound (P i) (L i) (one i) hd hs s x).trans ((weight i).2 x)
  · intro a b e
    have eq (r) : u (f a) + Y.f r (f a) - (u (f b) + Y.f r (f b)) =
        u (f a) - u (f b) + (Y.f r (f a) - Y.f r (f b)) := by ring
    simp_rw [eq]
    change Y.spread (f a) (f b) (u (f a) - u (f b)) ≤ _
    rw [spread]
    exact (sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left
      (flat (P i) (L i) (one i) hd (mark i) a b e) (nn i)).trans_eq
      (by rw [← sum_mul,mass,one_mul])
  · intro a b pos short
    obtain ⟨S,lo,keep⟩ := good (f a) (f b) pos short
    rw [Draw.variation,spread,scalarFactor,mul_assoc]
    apply (mul_le_mul_of_nonneg_right lo (mul_nonneg (cellFactor_pos ha hb hd).le pos.le)).trans
    rw [sum_mul]
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ S) ?_)
    · intro i hi
      obtain ⟨j,hx,hy,heavy,tiny⟩ := keep i hi
      exact mul_le_mul_of_nonneg_left
        (cell_gain (P i) (L i) (one i) hd ha (mark i j) a b hx hy heavy tiny) (nn i)
    · exact fun i _ _ => mul_nonneg (nn i) ((X i).spread_nonneg _ _ _)

#print axioms joint_bits
#print axioms weight_bounds
#print axioms scalarFactor_pos
#print axioms mix_cells
end

variable [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {n k b : ℕ}
  {T : Decomposition G n} {h : V → ℝ}

/-- Given any admissible input scalar, construct its random
perturbation. Each cell invokes the componentwise hypothesis at the
new lengths, so the component laws can depend on that input scalar. -/
theorem scalar (P : Pieces T k) (gc : G.Connected) (hl : Lengths G l)
    (pad : Padding (distance G l) α π) (ha : 0 < α) (ha' : α ≤ 1) (hb : 0 < β)
    (diam : ∀ x y, distance G l x y ≤ D)
    (a : Fin (n+1)) {Z : Set (T.bag a)} (core : Componentwise ((P.piece a).induce Zᶜ) β)
    (ne : Q.Nonempty) (exc : ∀ z ∈ Z, z.val ∈ Q)
    (hu : ∀ x y, |u x - u y| ≤ 2 * distance G l x y) :
    let _ := hl.metric gc
    ∃ Y, Scalar (P.piece a) Subtype.val Q u D (delta k) α
      (scalarFactor α π β (delta k)) Y := by
  let _ := hl.metric gc
  obtain ⟨Ω,fin,w,I,finI,F,nn,total,diamCell,far,good⟩ := cells (V := V) pad ha ha' Q
  have hs : delta k ≤ 1 := (delta_le k).trans (by norm_num)
  have bits (i : Ω) (j : I) : ∃ M : Law V, M.mass = 1 ∧
      Marked (P.piece a) Subtype.val dist ((F i).cell j) ((F i).size j) β (delta k) u M := by
    refine cell_bits P gc hl core hb (delta_pos k) (by linarith only [hs]) hu
      ((F i).pos j) (diamCell i j) ?_
    intro x hx z hz
    exact (far i j x hx).trans_le (infDist_le_dist_of_mem (exc z hz))
  choose L one mark using fun i => joint_bits (F i) (bits i)
  exact mix_cells w nn total F ne diam ha hb (delta_pos k) hs far good L one mark

/-- Uniform local factor before any of the auxiliary laws are mixed. -/
def localFactor (k : ℕ) (α π β : ℝ) := factor k (scalarFactor α π β (delta k))

lemma localFactor_pos (k : ℕ) (ha : 0 < α) (hp : 0 < π) (hb : 0 < β) :
    0 < localFactor k α π β :=
  factor_pos k (scalarFactor_pos ha hp hb (delta_pos k))

/-- The local core law of §7. Every exceptional set is chosen in its
own piece. A root vertex can be added to the anchors to make them
nonempty, at a cost of at most one extra point in the common bound. -/
theorem from_cores (P : Pieces T k) (gc : G.Connected) (hl : Lengths G l)
    (cores : P.Cores b β) (hb : 0 < β) (pad : Padding (distance G l) α π)
    (ha : 0 < α) (ha' : α ≤ 1) (hh : ∀ x y, |h x - h y| ≤ distance G l x y) :
    ∃ C : Law V, Fits (distance G l) h C ∧
      T.LocalCore gc hl (k+b+1) α (localFactor k α π β) C := by
  let _ := hl.metric gc
  choose Z sizeZ good using cores
  obtain ⟨o,_⟩ := P.bag_nonempty gc 0
  let A (a : Fin (n+1)) := T.input a ∪ Subtype.val '' Z a
  let Q (a) := if (A a).Nonempty then A a else insert o (A a)
  have inc (a) : A a ⊆ Q a := by
    unfold Q
    split
    · exact Set.Subset.rfl
    · exact Set.subset_insert ..
  have sub (a) : T.input a ⊆ Q a := fun _ hx => inc a (Or.inl hx)
  have ne (a) : (Q a).Nonempty := by
    unfold Q
    split
    · assumption
    · exact Set.insert_nonempty ..
  have small (a) : (Q a).ncard ≤ k+b+1 := by
    have base : (A a).ncard ≤ k+b := (Set.ncard_union_le _ _).trans
      (Nat.add_le_add (P.small a) ((Set.ncard_image_le (Z a).toFinite).trans (sizeZ a)))
    unfold Q
    split
    · exact base.trans (Nat.le_succ _)
    · exact (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right base 1)
  -- A diameter bound controls cutoffs but does not enter the lower factor.
  obtain ⟨r,hr⟩ := (Set.finite_range (fun p : V × V => distance G l p.1 p.2)).bddAbove
  have diam (x y) : distance G l x y ≤ max 1 r := le_max_of_le_right (hr ⟨(x,y),rfl⟩)
  refine local_law P gc hl hh (lt_max_of_lt_left zero_lt_one) diam sub ne small ?_
  intro _ a u hu
  refine scalar P gc hl pad ha ha' hb diam a (good a) (ne a) ?_ hu
  exact fun z hz => inc a (Or.inr ⟨z,hz,rfl⟩)

#print axioms scalar
#print axioms localFactor_pos
#print axioms from_cores
end GNRS.Assembly.Core
