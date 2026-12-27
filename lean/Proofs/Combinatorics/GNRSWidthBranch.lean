import Proofs.Combinatorics.GNRSWidthDuo
import Proofs.Combinatorics.GNRSAssemblyScheduleRoute

/-!
# Attaching children of a recording bag

Describe a partially assembled subtree by the set of children
already handled at its top bag. Distinct child subtrees have no
common bag. If they share a recorded point, its occurrences straddle
both adhesions and it occurs in the parent bag as well.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open Assembly SimpleGraph Finset Relation

namespace Branch

variable {V : Type*} {G : SimpleGraph V} {n : ℕ} {D : Decomposition G n}
  {b c d j : Fin (n+1)} {s : Finset (Fin (n+1))}


/-- A directed edge down the rooted tree. -/
def Child (D : Decomposition G n) (b c : Fin (n+1)) := c ≠ 0 ∧ D.parent c = b

theorem Child.lt (h : Child D b c) : b < c := h.2 ▸ D.earlier c h.1

/-- A descendant of a given bag can descend through only one child. -/
theorem unique (hc : Child D b c) (hd : Child D b d) (jc : D.Below j c) (jd : D.Below j d) :
    c = d := by
  let A := D.chain j
  obtain ⟨u,pu,hu,eu⟩ := A.occurs jc hc.1
  obtain ⟨v,pv,hv,ev⟩ := A.occurs jd hd.1
  cases u with
  | zero => omega
  | succ u =>
    cases v with
    | zero => omega
    | succ v =>
      have eq : A.node u = A.node v := by
        rw [← (A.step u hu).2, ← (A.step v hv).2, eu, ev, hc.2, hd.2]
      rcases lt_trichotomy u v with lt | same | gt
      · exact ((A.increasing lt (by omega)).ne eq).elim
      · exact eu.symm.trans (same ▸ ev)
      · exact ((A.increasing gt (by omega)).ne eq.symm).elim

/-- Recording region below one bag. -/
def region (D : Decomposition G n) (b : Fin (n+1)) : Set V :=
  {x | ∃ j, D.Below j b ∧ x ∈ D.bag j}

/-- A bag in a partially assembled subtree. -/
def Seen (D : Decomposition G n) (b : Fin (n+1)) (s : Finset (Fin (n+1))) (j : Fin (n+1)) :=
  j = b ∨ ∃ c ∈ s, D.Below j c

/-- Its recording region. -/
def partialRegion (D : Decomposition G n) (b : Fin (n+1)) (s : Finset (Fin (n+1))) : Set V :=
  {x | ∃ j, Seen D b s j ∧ x ∈ D.bag j}

theorem seen_insert : Seen D b (insert c s) j ↔ Seen D b s j ∨ D.Below j c := by
  simp only [Seen, mem_insert]
  grind

theorem partial_empty (D : Decomposition G n) (b : Fin (n+1)) :
    partialRegion D b ∅ = D.bag b := by
  ext x
  simp [partialRegion,Seen]

theorem partial_insert (D : Decomposition G n) (b c : Fin (n+1)) (s : Finset (Fin (n+1))) :
    partialRegion D b (insert c s) = partialRegion D b s ∪ region D c := by
  ext x
  simp only [partialRegion, seen_insert, region, Set.mem_ofPred_eq, Set.mem_union]
  grind

theorem outside (hc : Child D b c) (fresh : c ∉ s) (children : ∀ d ∈ s, Child D b d)
    (h : Seen D b s j) : ¬ D.Below j c := by
  intro jc
  rcases h with rfl | ⟨d,hd,jd⟩
  · exact hc.lt.not_ge jc.le
  · exact fresh ((unique hc (children _ hd) jc jd).symm ▸ hd)

theorem overlap (hc : Child D b c) (fresh : c ∉ s) (children : ∀ d ∈ s, Child D b d) :
    partialRegion D b s ∩ region D c ⊆ D.bag b ∩ D.input c := by
  rintro x ⟨⟨j,hj,hx⟩,i,hi,hx'⟩
  have mem := Decomposition.crossing hi (outside hc fresh children hj) hx' hx
  exact ⟨hc.2 ▸ ((Decomposition.input_iff hc.1).mp mem).2,mem⟩

/-- The finite set of children at a bag. -/
def children (D : Decomposition G n) (b : Fin (n+1)) : Finset (Fin (n+1)) :=
  univ.filter (Child D b)

theorem child_iff : c ∈ children D b ↔ Child D b c := by simp [children]

theorem seen_all : Seen D b (children D b) j ↔ D.Below j b := by
  constructor
  · rintro (rfl | ⟨c,hc,jc⟩)
    · exact .refl
    · exact ReflTransGen.tail jc (child_iff.mp hc)
  intro h
  rcases ReflTransGen.cases_tail h with e | ⟨c,jc,hc⟩
  · exact .inl e.symm
  · exact .inr ⟨c,child_iff.mpr hc,jc⟩

theorem partial_all (D : Decomposition G n) (b : Fin (n+1)) :
    partialRegion D b (children D b) = region D b := by
  simp only [partialRegion, seen_all, region]

#print axioms Child
#print axioms Child.lt
#print axioms unique
#print axioms region
#print axioms Seen
#print axioms partialRegion
#print axioms seen_insert
#print axioms partial_empty
#print axioms partial_insert
#print axioms outside
#print axioms overlap
#print axioms children
#print axioms child_iff
#print axioms seen_all
#print axioms partial_all

end Branch
end GNRS.Width
