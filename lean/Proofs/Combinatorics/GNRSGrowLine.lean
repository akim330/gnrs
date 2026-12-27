import Proofs.Combinatorics.GNRSGrowCarry
import Proofs.Combinatorics.GNRSGrowLeap

/-!
# Planar base families in linear order

`Lined P v` says that, read from the cut v, the chords of P are
{x i, y i} with

    x 0 < … < x (m-1) < y (m-1) < … < y 0.

Every planar transaction has this form from some cut. The form is kept
by subfamilies and by relabellings that ride to the cut v.
-/

noncomputable section
open scoped Classical
namespace GNRS.Bend

variable {n n' k l m : ℕ} {P P' Q F : Family n} {τ : Fin n → Fin n'}
  {u a b x y : Fin n} {v o : Fin n}

/-- The base family is a list of nested chords read from the cut v. -/
def Lined (P : Family n) (v : Fin n) : Prop :=
  ∃ m, ∃ A : Row P v m, A.Down ∧ A.family = P

/-- Two crossing chords in the same order on both banks are not planar. -/
theorem Row.up_not_planar (A : Row F o 2) (up : A.Up) : ¬ Planar F := by
  intro pl
  have xx := A.first (show (0 : Fin 2) < 1 by decide)
  have yy := up (show (0 : Fin 2) < 1 by decide)
  have xy := A.apart 1 0
  dsimp only [Function.comp_apply] at xx yy
  refine pl _ (A.chord 0) (A.x 0) (by simp) (A.y 0) (by simp) _ (A.chord 1)
    (A.x 1) (by simp) (A.y 1) (by simp) ?_ ?_
  · exact (between_clock o).mpr (.inl ⟨xx,xy⟩)
  exact (between_clock o).mpr (by omega)

/-- A planar transaction is listed in nested order from one of its cuts. -/
theorem Planar.lined (pl : Planar P) (hm : Matching P) (tr : Transaction P) :
    ∃ o, Lined P o := by
  obtain ⟨s,t,banks⟩ := tr
  rcases Nat.eq_zero_or_pos P.card with zero | pos
  · refine ⟨s,0,⟨Fin.elim0,Fin.elim0,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0⟩,
      fun i => i.elim0,?_⟩
    rw [Finset.card_eq_zero.mp zero]
    simp [Row.family]
  rcases banks.es hm (k := 2) (by omega) pos (by omega) with ⟨A,up,_⟩ | ⟨A,down,_⟩
  · exact (A.up_not_planar up pl).elim
  exact ⟨s,_,A,down,Finset.eq_of_subset_of_card_le A.sub A.size.ge⟩

namespace Lined

theorem planar (h : Lined P v) : Planar P := by
  obtain ⟨m,A,down,e⟩ := h
  exact e ▸ A.planar down

theorem transaction (h : Lined P v) : Transaction P := by
  obtain ⟨m,A,down,e⟩ := h
  rcases Nat.eq_zero_or_pos m with rfl | pos
  · refine ⟨v,v,fun p hp => ?_⟩
    rw [← e] at hp
    obtain ⟨i,_⟩ := A.mem_family.mp hp
    exact i.elim0
  refine ⟨v,A.y ⟨m-1,by omega⟩,fun p hp a ha b hb ne => ?_⟩
  rw [← e] at hp
  obtain ⟨i,rfl⟩ := A.mem_family.mp hp
  have low := A.apart i ⟨m-1,by omega⟩
  have high := (show StrictAnti (clock v ∘ A.y) from down).antitone
    (show i ≤ ⟨m-1,by omega⟩ from Fin.le_def.mpr (by simp only; omega))
  dsimp only [Function.comp_apply] at high
  rw [split_clock]
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact (ne rfl).elim
  · omega
  · omega
  exact (ne rfl).elim

/-- A subfamily keeps the nested order from the same cut. -/
theorem mono (h : Lined P v) (sub : P' ⊆ P) : Lined P' v := by
  obtain ⟨m,A,down,e⟩ := h
  let S : Finset (Fin m) := Finset.univ.filter fun i => ({A.x i,A.y i} : Chord n) ∈ P'
  let f := S.orderEmbOfFin rfl
  have mem (i) : ({A.x (f i),A.y (f i)} : Chord n) ∈ P' :=
    (Finset.mem_filter.mp (S.orderEmbOfFin_mem rfl i)).2
  have inc : StrictMono f := f.strictMono
  let B : Row P' v S.card :=
    ⟨A.x ∘ f,A.y ∘ f,mem,A.first.comp inc,fun i j => A.apart (f i) (f j)⟩
  refine ⟨_,B,fun _ _ ij => down (inc ij),B.sub.antisymm fun p hp => ?_⟩
  have hp' := sub hp
  rw [← e] at hp'
  obtain ⟨i,rfl⟩ := A.mem_family.mp hp'
  have hi : i ∈ Set.range f := by
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩)
  obtain ⟨j,rfl⟩ := hi
  exact B.mem_family.mpr ⟨j,rfl⟩

theorem relabel {w : Fin n'} (h : Lined P o) (r : Rides P τ o w) :
    Lined (relabel τ P) w := by
  obtain ⟨m,A,down,e⟩ := h
  exact ⟨m,A.relabel r,A.relabel_down r down,by rw [A.relabel_family r,e]⟩

end Lined

#print axioms Row.up_not_planar
#print axioms Planar.lined
#print axioms Lined.planar
#print axioms Lined.transaction
#print axioms Lined.mono
#print axioms Lined.relabel

end GNRS.Bend
