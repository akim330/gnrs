import Proofs.Combinatorics.GNRSGridRouteBlocks

/-!
# A grid minor from an aligned array

The row segments assigned to one grid column form a block. Reserve
one of its bands for each outgoing vertical edge, using a common good
tuple of rows throughout. Vertical detours stay in their own bands and
avoid the other selected rows. Thus a grid branch is a horizontal block
together with just its own outgoing detour. This is the contraction
argument of Lemma 8 in Diestel, Gorbunov, Jensen and Thomassen.
-/

noncomputable section
namespace GNRS.Grid.Route
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {n r d : ℕ}

/-- A sequence of disjoint bands with actual edges from each row
segment to its successor. -/
structure Aligned (G : SimpleGraph V) (r d : ℕ) where
  band : Fin d → Band G r
  apart : ∀ a b, a ≠ b → Disjoint (band a).region (band b).region
  step : ∀ i, ∀ a b : Fin d, a.val + 1 = b.val → Touch G ((band a).row i) ((band b).row i)

/-- The same selected rows participate in each reserved band. -/
structure Plan (A : Aligned G r d) (n : ℕ) where
  rows : Fin n → Fin r
  blocks : Blocks n d
  reserve : Fin n → Fin n → Fin d
  inside : ∀ i j, blocks.has j (reserve i j)
  unique : ∀ i j k, reserve i j = reserve k j → i = k
  good : ∀ i j, Good (A.band (reserve i j)).graph rows

namespace Aligned
variable (A : Aligned G r d)

/-- The entry at row i in block j of the selected subsequence. -/
private def slot (i j : Fin n) : Fin (n * n) :=
  ⟨j.val * n + i.val, by
    have hj := Nat.mul_le_mul_right n j.isLt
    rw [Nat.succ_mul] at hj
    omega⟩

/-- Start each block at its first selected band. Keep every intervening
band, so the horizontal rows remain connected after grouping. -/
theorem plan (hn : 0 < n) (hr : n * n ≤ r) (hd : r ^ n * (n * n) ≤ d) :
    Nonempty (Plan A n) := by
  obtain ⟨f,g,hg⟩ := repeated_tuple hn hr hd (fun a => (A.band a).graph)
    (fun a => (A.band a).connected ((Nat.mul_pos hn hn).trans_le hr))
  let z : Fin n := ⟨0,hn⟩
  let s (i j : Fin n) := g (slot i j)
  let cut (j : ℕ) := if h : j < n then (s z ⟨j,h⟩).val else d
  have first (j : Fin n) : cut j.val = (s z j).val := dite_eq_left j.isLt
  have last (i j : Fin n) : (s i j).val < cut (j.val + 1) := by
    unfold cut
    split
    · apply Fin.lt_def.mp
      apply g.strictMono
      apply Fin.lt_def.mpr
      simp [slot,z,Nat.add_mul]
    · exact (s i j).isLt
  let L : Blocks n d := {
    cut
    inc := fun j hj => (first ⟨j,hj⟩).trans_lt (last z ⟨j,hj⟩)
    bound := by simp [cut] }
  refine ⟨⟨f,L,s,?_,?_,fun i j => hg (slot i j)⟩⟩
  · intro i j
    refine ⟨(first j).trans_le ?_,last i j⟩
    exact Fin.le_def.mp (g.monotone (Fin.le_def.mpr (by simp [slot,z])))
  · intro i j k e
    have h := congrArg Fin.val (g.injective e)
    simp only [slot, Nat.add_left_cancel_iff] at h
    exact Fin.ext h

end Aligned
namespace Plan
variable {A : Aligned G r d} (P : Plan A n)

/-- The region of a row segment is uniquely determined. -/
private lemma locate {a b : Fin d} {x : V} (h : x ∈ (A.band a).region)
    (k : x ∈ (A.band b).region) : a = b :=
  Classical.byContradiction fun ne => Set.disjoint_left.mp (A.apart _ _ ne) h k

/-- In the last row keep the reserved segment without extending it.
Earlier rows consume just one band for their vertical edge. -/
private theorem extend (i j : Fin n) :
    let B := A.band (P.reserve i j)
    ∃ D ⊆ B.region, (G.induce D).Connected ∧ B.row (P.rows i) ⊆ D ∧
      (∀ k, k ≠ i → Disjoint (B.row (P.rows k)) D) ∧
      ∀ k : Fin n, i.val + 1 = k.val → Touch G D (B.row (P.rows k)) := by
  have good := P.good i j
  by_cases next : i.val + 1 < n
  · let k : Fin n := ⟨i.val + 1,next⟩
    obtain ⟨D,sub,c,a,b,t⟩ := (A.band _).route good i k rfl
    exact ⟨D,sub,c,a,b,fun l h => (show k = l from Fin.ext h) ▸ t⟩
  · exact ⟨_,fun _ h => .inr ⟨_,h⟩,(A.band _).conn _,Set.Subset.refl _,
      fun _ ne => (A.band _).apart _ _ (good.inj.ne ne),fun _ h => by omega⟩

/-- Contract a horizontal block and its reserved extension to each
grid vertex. All touching witnesses remain genuine edges of G. -/
theorem model (P : Plan A n) : Nonempty (Model G n) := by
  choose D sub dc base avoid vertical using P.extend
  let R (i : Fin n) (a : Fin d) := (A.band a).row (P.rows i)
  let H (i j : Fin n) := P.blocks.part (R i) j
  let B (z : Fin n × Fin n) := H z.1 z.2 ∪ D z.1 z.2
  have belongs (i j : Fin n) {x : V} (hx : x ∈ B (i,j)) :
      ∃ a, P.blocks.has j a ∧ x ∈ (A.band a).region := by
    rcases hx with ⟨a,ha,hx⟩ | hx
    · exact ⟨a,ha,.inr ⟨_,hx⟩⟩
    · exact ⟨_,P.inside i j,sub _ _ hx⟩
  have separate (i k j : Fin n) (ne : i ≠ k) : Disjoint (H i j) (D k j) := by
    refine Set.disjoint_left.mpr ?_
    rintro x ⟨a,_,hx⟩ h
    have eq := locate (A := A) (a := a) (.inr ⟨_,hx⟩) (sub k j h)
    subst a
    exact Set.disjoint_left.mp (avoid k j i ne) hx h
  have dis (z t : Fin n × Fin n) (ne : z ≠ t) : Disjoint (B z) (B t) := by
    obtain ⟨i,j⟩ := z
    obtain ⟨k,l⟩ := t
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,ha,mem⟩ := belongs _ _ hx
    obtain ⟨b,hb,mem'⟩ := belongs _ _ hy
    have eq := locate mem mem'
    subst b
    have jl := P.blocks.unique ha hb
    subst l
    have ik : i ≠ k := fun e => ne (by rw [e])
    rcases hx with h | h <;> rcases hy with h' | h'
    · obtain ⟨b,_,u⟩ := h
      obtain ⟨c,_,v⟩ := h'
      have eq' := locate (A := A) (a := b) (b := c) (.inr ⟨_,u⟩) (.inr ⟨_,v⟩)
      subst c
      exact Set.disjoint_left.mp ((A.band b).apart _ _ ((P.good i j).inj.ne ik)) u v
    · exact Set.disjoint_left.mp (separate i k j ik) h h'
    · exact Set.disjoint_left.mp (separate k i j ik.symm) h' h
    · exact ik (P.unique _ _ _ (locate (sub i j h) (sub k j h')))
  have conn (z : Fin n × Fin n) : (G.induce (B z)).Connected := by
    obtain ⟨i,j⟩ := z
    have c := P.blocks.connected (R i) (fun a => (A.band a).conn _) (A.step _) j
    obtain ⟨x,hx⟩ := ((A.band (P.reserve i j)).conn (P.rows i)).nonempty
    exact induce_union_connected c.preconnected (dc _ _).preconnected
      ⟨x,P.blocks.sub _ (P.inside i j) hx,base _ _ hx⟩
  have across (i j l : Fin n) (jl : j.val + 1 = l.val) : Touch G (B (i,j)) (B (i,l)) :=
    (P.blocks.touch (R i) (A.step _) j l jl).mono Set.subset_union_left Set.subset_union_left
  have down (i j k : Fin n) (ik : i.val + 1 = k.val) : Touch G (B (i,j)) (B (k,j)) :=
    (vertical i j k ik).mono Set.subset_union_right
      ((P.blocks.sub (R k) (P.inside i j)).trans Set.subset_union_left)
  refine ⟨⟨B,conn,dis,?_⟩⟩
  rintro ⟨i,j⟩ ⟨k,l⟩ edge
  simp only [square, boxProd_adj, pathGraph_adj] at edge
  rcases edge with ⟨ik,rfl⟩ | ⟨jl,rfl⟩
  · exact ik.elim (down i j k) (fun h => (down k j i h).symm)
  · exact jl.elim (across i j l) (fun h => (across i l j h).symm)

end Plan

/-- Sufficiently many horizontal rows and aligned columns give an
actual grid model, with no bound on the length of any segment. -/
theorem Aligned.model (A : Aligned G r d) (hn : 0 < n) (hr : n * n ≤ r)
    (hd : r ^ n * (n * n) ≤ d) : Nonempty (Model G n) := by
  obtain ⟨P⟩ := A.plan hn hr hd
  exact P.model

#print axioms Aligned
#print axioms Plan
#print axioms Aligned.slot
#print axioms Aligned.plan
#print axioms Plan.locate
#print axioms Plan.extend
#print axioms Plan.model
#print axioms Aligned.model

end GNRS.Grid.Route
