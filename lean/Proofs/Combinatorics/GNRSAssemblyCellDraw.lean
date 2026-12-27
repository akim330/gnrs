module

public import Proofs.Combinatorics.GNRSAssemblyPartitions
public import Proofs.Combinatorics.GNRSAssemblyBands

/-!
# A finite draw of local cells in the ambient metric

For the local law of §7 of `Papers/gnrs-article.tex`, fix the anchors
before drawing any partitions. A fair coin selects a parity of dyadic
bands in the distance to the anchors. On that parity, use one partition
per band at a sixteenth of its lower radius. All cells live on the host,
so the same draw also controls the weight at points outside the piece.
-/

@[expose] public section

noncomputable section
namespace GNRS.Assembly.Core
open Cells Metric Finset
open scoped Classical

universe u
variable {V : Type u} [MetricSpace V] {α : ℝ}

/-- A cell is specified by its scale and the partition label.
Unselected scales and unused labels simply give empty cells. -/
private def regions (Q : Set V) (J : Finset ℤ) (p : Bool) (L : ℤ → V → V) :
    Family V (J × V) where
  cell i := {x | parity i.1 = p ∧
    infDist x Q ∈ Set.Ioo (rad i.1) (4 * rad i.1) ∧ L i.1 x = i.2}
  size i := Cells.size i.1
  pos i := size_pos i.1
  unq := by
    rintro ⟨j,v⟩ ⟨k,w⟩ x ⟨pj,hj,hv⟩ ⟨pk,hk,hw⟩
    have eq : j = k := Subtype.ext (Cells.same hj hk (pj.trans pk.symm))
    subst k
    have eq' : v = w := hv.symm.trans hw
    rw [eq']

/-- The closed padding ball lies in the open band because its center
is well inside the band and the distance to the anchors is 1-Lipschitz. -/
private lemma region_hit {x y : V} {Q : Set V} {J : Finset ℤ} {j : ℤ} (hj : j ∈ J)
    (ha : 0 < α) (ha' : α ≤ 1) (near : dist x y ≤ α/576 * infDist y Q)
    (lo : 4 * rad j / 3 ≤ infDist y Q) (hi : infDist y Q ≤ 8 * rad j / 3)
    (L : ℤ → V → V) (pad : ∀ z, dist y z ≤ α * Cells.size j → L j z = L j y) :
    let P := regions Q J (parity j) L
    ∃ i, x ∈ P.cell i ∧ y ∈ P.cell i ∧ α * P.size i ≤ P.weight y ∧
      dist x y ≤ α * P.size i / 12 := by
  let P := regions Q J (parity j) L
  let i : J × V := (⟨j,hj⟩, L j y)
  have hr := rad_pos j
  have hs := mul_pos ha (size_pos j)
  have small := mul_le_of_le_one_left (size_pos j).le ha'
  have short : dist x y ≤ α * Cells.size j / 12 := by
    unfold Cells.size
    linarith only [near,mul_le_mul_of_nonneg_left hi ha.le,mul_pos ha hr]
  have all (z : V) (hz : dist y z ≤ α * Cells.size j) : z ∈ P.cell i := by
    have lip := (lipschitz_infDist_pt Q).dist_le_mul y z
    rw [Real.dist_eq,NNReal.coe_one,one_mul] at lip
    obtain ⟨h₁,h₂⟩ := abs_le.mp lip
    have bound : dist y z ≤ rad j / 16 := hz.trans small
    refine ⟨rfl,show infDist z Q ∈ Set.Ioo (rad j) (4 * rad j) from ?_,pad z hz⟩
    constructor <;> linarith only [hr,lo,hi,h₁,h₂,bound]
  have center := all y (by rw [dist_self]; exact hs.le)
  exact ⟨i,all x (by rw [dist_comm]; linarith only [short,hs]),center,
    P.padded center small (fun z hz => all z hz.le),short⟩

/-- One experiment works simultaneously for every short pair. The
probability for a given pair loses only the factor two for parity.
The proof also covers empty hosts and empty anchor sets. -/
theorem cells {V : Type u} [Fintype V] [MetricSpace V] {α π : ℝ}
    (pad : Padding (V := V) dist α π) (ha : 0 < α) (ha' : α ≤ 1) (Q : Set V) :
    ∃ (Ω : Type) (_ : Fintype Ω) (w : Ω → ℝ) (ι : Type u) (_ : Fintype ι)
      (P : Ω → Family V ι),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∀ i j, ∀ x ∈ (P i).cell j, ∀ y ∈ (P i).cell j, dist x y ≤ (P i).size j) ∧
      (∀ i j, ∀ x ∈ (P i).cell j, (P i).size j < infDist x Q) ∧
      ∀ x y, 0 < dist x y → dist x y ≤ α/576 * infDist y Q →
        ∃ S : Finset Ω, π/2 ≤ ∑ i ∈ S, w i ∧
          ∀ i ∈ S, ∃ j, x ∈ (P i).cell j ∧ y ∈ (P i).cell j ∧
            α * (P i).size j ≤ (P i).weight y ∧ dist x y ≤ α * (P i).size j / 12 := by
  -- One preferred index per vertex suffices, even if the distances
  -- to the anchors span arbitrarily many orders of magnitude.
  let J := univ.image (Slots.bandIndex Q)
  obtain ⟨Ω,fin,w,L,nn,one,diam,good⟩ :=
    Schedule.partitions pad J (show 0 < (1:ℝ)/16 by norm_num)
  let P (i : Bool × Ω) := regions Q J i.1 (L i.2)
  have scale (j : ℤ) : 1 / 16 * (2:ℝ)^j = Cells.size j := by
    unfold Cells.size rad
    ring
  refine ⟨Bool × Ω,inferInstance,fun i => w i.2 / 2,J × V,inferInstance,P,
    fun i => div_nonneg (nn i.2) (by norm_num),?_,?_,?_,?_⟩
  · rw [Fintype.sum_prod_type,Fintype.sum_bool]
    norm_num [← sum_div,one]
  · intro i j x hx y hy
    have h := diam i.2 j.1 j.1.property x y (hx.2.2.trans hy.2.2.symm)
    rw [scale] at h
    exact h
  · intro i j x hx
    change rad j.1 / 16 < infDist x Q
    linarith only [hx.2.1.1,rad_pos j.1]
  intro x y hxy near
  let j := Slots.bandIndex Q y
  have hj : j ∈ J := mem_image_of_mem _ (mem_univ y)
  have hρ : 0 < infDist y Q := pos_of_mul_pos_right (hxy.trans_le near) (by positivity)
  obtain ⟨lo,hi⟩ := Slots.bandIndex_spec hρ
  obtain ⟨S,prob,ball⟩ := good j hj y
  refine ⟨{parity j} ×ˢ S,?_,?_⟩
  · rw [sum_product,sum_singleton,← sum_div]
    exact div_le_div_of_nonneg_right prob (by norm_num)
  rintro ⟨p,i⟩ hpi
  obtain ⟨hp,hiS⟩ := mem_product.mp hpi
  have he : p = parity j := mem_singleton.mp hp
  subst p
  have hit := ball i hiS
  rw [scale] at hit
  exact region_hit hj ha ha' near lo hi (L i) hit

end GNRS.Assembly.Core
