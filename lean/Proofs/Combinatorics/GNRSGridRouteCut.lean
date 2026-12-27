import Proofs.Combinatorics.GNRSGridTight

/-!
# A critical edge cuts all the rows in order

Delete an edge between positions m and m+1 on one row. Given a
separator of order less than the size of the linkage, mark every
occurrence of a separator vertex and additionally mark position m+1
on the distinguished row. Each mark can occur at only one position
because the linkage consists of simple, mutually disjoint paths.
Each row must carry a mark. Counting shows that the position of the
mark on each row is unique. This gives an order statement on every
row, even when the separator includes endpoints of the linkage.
-/

noncomputable section
open scoped Classical Sym2
namespace GNRS.Grid.Route
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {t : ℕ}

/-- The full linkage, including the rows that need not participate
in the final array. They are needed to account for the separator. -/
structure Rows (G : SimpleGraph V) (t : ℕ) where
  a : Fin t → V
  b : Fin t → V
  p : ∀ i, G.Walk (a i) (b i)
  simple : ∀ i, (p i).IsPath
  apart : ∀ i j, i ≠ j → ∀ z, z ∈ (p i).support → z ∉ (p j).support

namespace Rows

variable (R : Rows G t)

/-- A vertex of the linkage determines both its row and its index. -/
lemma identify {i j : Fin t} {k l : ℕ} (hk : k ≤ (R.p i).length)
    (hl : l ≤ (R.p j).length) (e : (R.p i).getVert k = (R.p j).getVert l) :
    i = j ∧ k = l := by
  have ij : i = j := by
    by_contra ne
    exact R.apart i j ne _ ((R.p i).getVert_mem_support k)
      (e.symm ▸ (R.p j).getVert_mem_support l)
  subst j
  exact ⟨rfl,(R.simple i).getVert_injOn hk hl e⟩

/-- No other step of any row can use the deleted edge, even in
reverse order. -/
private lemma deleted {u i : Fin t} {m k : ℕ} (hm : m < (R.p u).length)
    (hk : k < (R.p i).length)
    (e : s((R.p i).getVert k,(R.p i).getVert (k + 1)) =
      s((R.p u).getVert m,(R.p u).getVert (m + 1))) : i = u ∧ k = m := by
  rcases Sym2.eq_iff.mp e with ⟨h,_⟩ | ⟨a,b⟩
  · exact R.identify hk.le hm.le h
  · have h₁ := (R.identify hk.le hm a).2
    have h₂ := (R.identify hk hm.le b).2
    omega

/-- The extra mark is named by none. A separator vertex names its
own mark, independently of the row on which it lies. -/
private def Mark (u : Fin t) (m : ℕ) (C : Set V) (i : Fin t) (k : ℕ) :
    Option C → Prop
  | none => i = u ∧ k = m + 1
  | some v => k ≤ (R.p i).length ∧ (R.p i).getVert k = v.val

private lemma unique_mark {u : Fin t} {m : ℕ} {C : Set V} {i j : Fin t} {k l : ℕ}
    {v : Option C} (a : R.Mark u m C i k v) (b : R.Mark u m C j l v) :
    i = j ∧ k = l := by
  cases v with
  | none => exact ⟨a.1.trans b.1.symm,a.2.trans b.2.symm⟩
  | some v => exact R.identify a.1 b.1 (a.2.trans b.2.symm)

variable {u : Fin t} {m : ℕ} {A B : Set V}

/-- On a portion running from A to B, its first visit to B is
marked. If this is not a separator vertex, the preceding step has
to be the deleted edge. -/
private lemma entry (hm : m < (R.p u).length)
    (sep : Separation (G.deleteEdges {s((R.p u).getVert m,(R.p u).getVert (m+1))}) A B)
    (i : Fin t) {l r : ℕ} (lr : l ≤ r) (hr : r ≤ (R.p i).length)
    (a : (R.p i).getVert l ∈ A) (b : (R.p i).getVert r ∈ B) :
    ∃ k, l ≤ k ∧ k ≤ r ∧ (R.p i).getVert k ∈ B ∧ ∃ v, R.Mark u m (A ∩ B) i k v := by
  have ex : ∃ k, l ≤ k ∧ (R.p i).getVert k ∈ B := ⟨r,lr,b⟩
  let k := Nat.find ex
  obtain ⟨lk,hk⟩ := Nat.find_spec ex
  have kr : k ≤ r := Nat.find_min' ex ⟨lr,b⟩
  refine ⟨k,lk,kr,hk,?_⟩
  by_cases ha : (R.p i).getVert k ∈ A
  · exact ⟨some ⟨_,ha,hk⟩,kr.trans hr,rfl⟩
  have lt : l < k := lt_of_le_of_ne lk fun e => ha (e ▸ a)
  have miss : (R.p i).getVert (k-1) ∉ B :=
    fun h => (Nat.not_le_of_gt (show k-1 < k by omega))
      (show k ≤ k-1 from Nat.find_min' ex ⟨by omega,h⟩)
  have prev : (R.p i).getVert (k-1) ∈ A := by
    have cov : (R.p i).getVert (k-1) ∈ A ∪ B := by rw [sep.cover]; trivial
    exact cov.resolve_right miss
  have hstep : k-1 < (R.p i).length := by omega
  have eq : k-1+1 = k := by omega
  have used : s((R.p i).getVert (k-1),(R.p i).getVert (k-1+1)) =
      s((R.p u).getVert m,(R.p u).getVert (m+1)) := by
    by_contra ne
    have e := (deleteEdges_adj
      (s := {s((R.p u).getVert m,(R.p u).getVert (m+1))})).mpr
      ⟨(R.p i).adj_getVert_succ hstep,ne⟩
    rw [eq] at e
    exact sep.apart _ ⟨prev,miss⟩ _ ⟨hk,ha⟩ e
  obtain ⟨iu,km⟩ := R.deleted hm hstep used
  exact ⟨none,iu,by omega⟩

/-- All marks are used up by one crossing of each row. Thus the side
of any nonseparator vertex of a row can be read off from its index. -/
theorem split [Fintype V] (hm : m < (R.p u).length)
    (sep : Separation (G.deleteEdges {s((R.p u).getVert m,(R.p u).getVert (m+1))}) A B)
    (a : ∀ i, R.a i ∈ A) (b : ∀ i, R.b i ∈ B) (small : (A ∩ B).ncard < t) :
    ∃ cut : Fin t → ℕ, cut u = m + 1 ∧
      ∀ i k, k ≤ (R.p i).length → (R.p i).getVert k ∉ A ∩ B →
        (k < cut i ↔ (R.p i).getVert k ∈ A) := by
  choose cut _ le side f marks using fun i =>
    R.entry hm sep i (Nat.zero_le _) le_rfl (by simpa using a i) (by simpa using b i)
  have inj : Function.Injective f := by
    intro i j eq
    exact (R.unique_mark (marks i) (eq.symm ▸ marks j)).1
  have onto : Function.Surjective f := by
    by_contra h
    have bad := Fintype.card_lt_of_injective_not_surjective f inj h
    rw [Fintype.card_fin,Fintype.card_option,Set.fintypeCard_eq_ncard] at bad
    omega
  have forced (i k) (h : ∃ v, R.Mark u m (A ∩ B) i k v) : k = cut i := by
    obtain ⟨v,hv⟩ := h
    obtain ⟨j,eq⟩ := onto v
    subst v
    obtain ⟨rfl,e⟩ := R.unique_mark hv (marks j)
    exact e
  refine ⟨cut,(forced u (m+1) ⟨none,rfl,rfl⟩).symm,?_⟩
  intro i k hk off
  constructor
  · intro lt
    have cov : (R.p i).getVert k ∈ A ∪ B := by rw [sep.cover]; trivial
    refine cov.resolve_right fun h => ?_
    obtain ⟨l,_,lk,_,mark⟩ := R.entry hm sep i (Nat.zero_le k) hk (by simpa using a i) h
    exact lt.not_ge ((forced i l mark) ▸ lk)
  · intro h
    obtain ⟨l,kl,_,_,mark⟩ := R.entry hm sep i hk le_rfl h (by simpa using b i)
    apply lt_of_le_of_ne (kl.trans_eq (forced i l mark))
    exact fun e => off ⟨h,e.symm ▸ side i⟩

#print axioms Rows
#print axioms identify
#print axioms deleted
#print axioms Mark
#print axioms unique_mark
#print axioms entry
#print axioms split

end Rows
end GNRS.Grid.Route
