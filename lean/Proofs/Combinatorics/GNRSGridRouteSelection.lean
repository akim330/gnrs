import Proofs.Combinatorics.GNRSGridRouteOrder

/-!
# Selecting columns in simultaneous order

On a distinguished row sort the columns by first contact. Use d
consecutive groups of d*t such columns and one more column at the
end. Just before the first contact following each group, delete the
incoming edge and take its small separator. Fewer than d*t vertices
occur in the union of the separators. Each group therefore contains a
column avoiding the whole union. The cut following any group orders
its chosen column before every later chosen column on every row.
-/

noncomputable section
open scoped Classical
namespace GNRS.Grid.Route.Columns
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {t h d w : ℕ} (Q : Columns G h)

/-- A small forbidden set misses one of any sufficiently many
pairwise disjoint columns. -/
private theorem avoid (s : Finset V) (small : s.card < w)
    (f : Fin w → Fin h) (inj : Function.Injective f) :
    ∃ i, Disjoint (Q.q (f i)) (s : Set V) := by
  by_contra! bad
  choose x hx hx' using fun i => Set.not_disjoint_iff.mp (bad i)
  let v (i : Fin w) : s := ⟨x i,hx' i⟩
  have vi : Function.Injective v := by
    intro i j eq
    have e : x i = x j := congrArg Subtype.val eq
    by_contra ne
    exact Set.disjoint_left.mp (Q.apart _ _ (inj.ne ne)) (hx i) (e.symm ▸ hx j)
  have le := Fintype.card_le_of_injective v vi
  rw [Fintype.card_fin,Fintype.card_coe] at le
  exact small.not_ge le

/-- Use all separators simultaneously. No column will be tested
against a separator chosen after the column selection. -/
private theorem spare [Fintype V] (hd : 0 < d)
    (W : Fin d → Set V) (small : ∀ j, (W j).ncard < t)
    (f : Fin (d*t) → Fin h) (inj : Function.Injective f) :
    ∃ i, ∀ j, Disjoint (Q.q (f i)) (W j) := by
  let s := Finset.univ.biUnion fun j => (W j).toFinset
  have bound : s.card < d*t := by
    calc
      s.card ≤ ∑ j, (W j).toFinset.card := Finset.card_biUnion_le
      _ < ∑ _ : Fin d, t := Finset.sum_lt_sum_of_nonempty ⟨⟨0,hd⟩,Finset.mem_univ _⟩
        (fun j _ => by rw [← Set.ncard_eq_toFinset_card']; exact small j)
      _ = d*t := by simp
  obtain ⟨i,hi⟩ := Q.avoid s bound f inj
  refine ⟨i,fun j => hi.mono_right ?_⟩
  intro v hv
  exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Set.mem_toFinset.mpr hv⟩

/-- All occurrences on each row respect a common order. There is no
restriction on the unchosen rows or columns, nor a requirement that
a chosen column meet each row in a single interval. -/
theorem ordered [Fintype V] (R : Rows G t) {S T : Set V}
    (src : ∀ i, R.a i ∈ S) (dst : ∀ i, R.b i ∈ T)
    (critical : Critical G S T Q.q t) (u : Fin t) (hd : 0 < d)
    (J : Finset (Fin h)) (large : (d*d+1)*t ≤ J.card)
    (hit : ∀ j ∈ J, ∃ z ∈ (R.p u).support, z ∈ Q.q j) :
    ∃ f : Fin d → Fin h, Function.Injective f ∧ (∀ j, f j ∈ J) ∧
      ∀ (i : Fin t) (j k : Fin d), j < k →
      ∀ a, a ≤ (R.p i).length → (R.p i).getVert a ∈ Q.q (f j) →
      ∀ b, b ≤ (R.p i).length → (R.p i).getVert b ∈ Q.q (f k) → a < b := by
  obtain ⟨f,g,inj,mem,at_pos,free⟩ := Q.first_contacts (R.p u) J hit
  have ht := Nat.zero_lt_of_lt u.isLt
  let w := d*t
  have hw : 0 < w := Nat.mul_pos hd ht
  have extra : d*w < J.card := by
    rw [Nat.add_mul,Nat.mul_assoc,one_mul] at large
    unfold w
    omega
  -- The rank of the first contact immediately after each group.
  let endIdx (j : Fin d) : Fin J.card :=
    ⟨(j.val+1)*w, lt_of_le_of_lt (Nat.mul_le_mul_right w j.isLt) extra⟩
  have pos (j : Fin d) : 0 < g (endIdx j) := by
    have he : 0 < (endIdx j).val := Nat.mul_pos (Nat.succ_pos _) hw
    exact Nat.zero_lt_of_lt (g.strictMono (show (⟨0,he.trans (endIdx j).isLt⟩ : Fin J.card) <
      endIdx j from he))
  have cuts (j : Fin d) :
      ∃ (W : Set V) (cut : Fin t → ℕ), W.ncard < t ∧
        ∀ a, Disjoint (Q.q (f a)) W →
          ∀ i b, b ≤ (R.p i).length → (R.p i).getVert b ∈ Q.q (f a) →
            (b < cut i ↔ a < endIdx j) := by
    let e := endIdx j
    have p : 0 < g e := pos j
    have le := (at_pos e).1
    have eq : g e - 1 + 1 = g e := by omega
    obtain ⟨W,cut,small,order⟩ := Q.profile R src dst critical u (g e - 1)
      (by omega) (by rw [eq]; exact free e p)
    refine ⟨W,cut,small,?_⟩
    intro a off i b hb qb
    have which := order (f a) off (g a) (at_pos a).1 (at_pos a).2 i b hb qb
    rw [eq] at which
    exact which.trans g.lt_iff_lt
  choose W cut small order using cuts
  -- Rank a within group j gives one candidate column.
  let pick (j : Fin d) (a : Fin w) : Fin J.card :=
    ⟨j.val*w+a.val, by
      have t' := (endIdx j).isLt
      simp only [endIdx,Nat.succ_mul] at t'
      omega⟩
  have earlier (j : Fin d) (a : Fin w) : pick j a < endIdx j := by
    apply Fin.lt_def.mpr
    simp [pick,endIdx,Nat.add_mul]
  have later (j k : Fin d) (jk : j < k) (a : Fin w) : endIdx j ≤ pick k a :=
    Nat.le_trans (Nat.mul_le_mul_right w jk) (Nat.le_add_right _ _)
  have spare_in (j : Fin d) :
      ∃ a, ∀ k, Disjoint (Q.q (f (pick j a))) (W k) := by
    apply Q.spare hd W small (fun a => f (pick j a))
    intro a b e
    have eq := congrArg Fin.val (inj e)
    simp only [pick,Nat.add_left_cancel_iff] at eq
    exact Fin.ext eq
  choose offset avoids using spare_in
  let sel (j : Fin d) := pick j (offset j)
  have inc : StrictMono sel :=
    fun j k h => (earlier j _).trans_le (later j k h _)
  refine ⟨fun j => f (sel j),inj.comp inc.injective,fun j => mem _,?_⟩
  intro i j k jk a ha qa b hb qb
  have left := (order j (sel j) (avoids j j) i a ha qa).mpr (earlier j _)
  have right := (order j (sel k) (avoids k j) i b hb qb).not.mpr
    (not_lt_of_ge (later j k jk _))
  exact left.trans_le (not_lt.mp right)

#print axioms avoid
#print axioms spare
#print axioms ordered

end GNRS.Grid.Route.Columns
