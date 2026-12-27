import Proofs.Combinatorics.GNRSSteinerClique

/-!
# Creating a group in a region with a fully visible bag

The new rank equals the previous number of unassigned vertices. All
older ranks are strictly larger. Thus a walk avoiding older groups and
reaching the new group was entirely unassigned just before this edit.
-/

noncomputable section
open scoped Classical
namespace GNRS.Steiner
open SimpleGraph Problem Finset

variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ}
  {s s' : Stage V} {S A T : Set V} {B : Finset ℕ} {d : ℝ} {h i : ℕ}
  {x y : V} {c : V → V}

/-- The new points are exactly the vertices of this rank. -/
structure Birth (s s' : Stage V) (S A : Set V) (B : Finset ℕ) (c : V → V) : Prop
    extends Edit s s' S A B (insert s.count B) where
  less : s'.count < s.count
  fresh_rank : ∀ x ∈ A, s'.rank x = s.count
  fresh_center : ∀ x ∈ A, s'.center x = c x

namespace Birth
variable (N : Birth s s' S A B c)
include N

theorem positive_count : 0 < s.count := lt_of_le_of_lt (Nat.zero_le _) N.less

theorem mem (F : Frame G h s) (hx : s'.rank x = s.count) : x ∈ A := by
  by_contra e
  rw [N.rank x e] at hx
  exact (F.age x (N.positive_count.trans_eq hx.symm)).ne hx.symm

theorem low (F : Frame G h s) : s'.below s.count ⊆ s.free := by
  intro z hz
  have le := N.toEdit.below _ hz
  change s.rank z ≤ s.count at le
  exact Nat.eq_zero_of_not_pos fun h => le.not_gt (F.age z h)

theorem touching (Z : Zone G s S B) (F : Frame G h s)
    (vis : ∀ i ∈ B, Sees G s A i) (hi : i ∈ B) : s'.touch G s.count i := by
  obtain ⟨a, ha, b, e, hb⟩ := vis i hi
  have h := N.positive_count.trans (Z.age F hi)
  exact ⟨a, b, N.fresh_rank _ ha, (N.unchanged (h.trans_eq hb.symm)).1.trans hb, e⟩

theorem linked (F : Frame G h s) (area : Area G A) (hi : 0 < i) :
    Area G {x | s'.rank x = i} := by
  by_cases e : i = s.count
  · subst i
    have eq : {x | s'.rank x = s.count} = A := Set.ext fun x =>
      ⟨fun h => N.mem F h, N.fresh_rank x⟩
    rwa [eq]
  have eq : {x | s'.rank x = i} = {x | s.rank x = i} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    by_cases hx : x ∈ A
    · rw [N.fresh_rank _ hx, show s.rank x = 0 from N.base (N.sub hx)]
      exact iff_of_false (Ne.symm e) hi.ne
    · rw [N.rank x hx]
  rw [eq]
  exact F.linked i hi

theorem frame [Finite V] (Z : Zone G s S B) (F : Frame G h s) (width : B.card < h)
    (area : Area G A) (vis : ∀ i ∈ B, Sees G s A i) : Frame G h s' := by
  apply N.toEdit.frame Z F
  · rw [union_eq_right.mpr (subset_insert _ _)]
    exact (card_insert_le _ _).trans width
  · intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact N.less
    · exact N.less.trans (Z.age F hi)
  · intro x hx
    rw [N.fresh_rank x hx]
    exact mem_insert_self _ _
  · exact fun _ hx _ hy e => mem_insert_of_mem (Z.edge F hx hy e)
  · intro i hi j hj ne
    rcases mem_insert.mp hi with rfl | hi
    · exact N.touching Z F vis (mem_of_mem_insert_of_ne hj (Ne.symm ne))
    rcases mem_insert.mp hj with rfl | hj
    · obtain ⟨x, y, hx, hy, e⟩ := N.touching Z F vis hi
      exact ⟨y, x, hy, hx, e.symm⟩
    · exact N.toEdit.touch (N.positive_count.trans (Z.age F hi))
        (N.positive_count.trans (Z.age F hj)) (Z.touch F hi hj ne)
  · exact fun _ hi => N.linked F area hi

/-- Centers in the new group retain their packing in the full region
because the relevant walks cannot reach older groups. -/
theorem pack (Z : Zone G s S B) (H : Buffered G l h d s)
    (fill : Fill G l S T d A c) (ts : T ⊆ S) (packed : Packed G l h d S T)
    (hx : 0 < s'.rank x) : AtCenter G l h d s' x := by
  by_cases e : s'.rank x = s.count
  · have xa := N.mem H.toFrame e
    obtain ⟨I, cnt, good⟩ := packed _ (fill.lands _ xa)
    refine ⟨I, cnt, ?_⟩
    intro y hy
    have ya := N.mem H.toFrame (hy.trans e)
    rw [N.fresh_center _ xa, N.fresh_center _ ya, e]
    intro p hp lp
    exact good _ (fill.lands _ ya) p (Z.inside (ts (fill.lands _ xa))
      (hp.mono (N.low H.toFrame))) lp
  · apply N.toEdit.inherit_pack H hx
    intro y hy
    have ya : y ∉ A := fun h => e (hy.symm.trans (N.fresh_rank _ h))
    exact ⟨y, (N.rank y ya).symm.trans hy, N.center _ ya⟩

/-- At most `h` units need reserving, leaving the one unit used
to grow from the chosen center on the skeleton. -/
theorem reserve (hd : 0 < d) (F : Frame G h s')
    (fill : Fill G l S T d A c) (ts : T ⊆ S) (hx : x ∈ A) :
    Reaches G l h d s' x (older (insert s.count B) (s'.rank x)).card := by
  obtain ⟨p, hp, lp⟩ := fill.internal ts hx
  have size : (older (insert s.count B) (s'.rank x)).card ≤ h := by
    have w := F.width x
    rw [N.fresh x hx] at w
    exact (card_le_card ((filter_subset _ _).trans subset_union_right)).trans w
  unfold Reaches
  rw [N.fresh_center _ hx]
  refine ⟨p, hp.mono ?_, ?_⟩
  · rintro z ⟨za, ze⟩
    exact ⟨(N.fresh_rank _ za).trans (N.fresh_rank _ hx).symm,
      (N.fresh_center _ za).trans (ze.trans (N.fresh_center _ hx).symm)⟩
  · unfold radius
    linarith only [lp, mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr size) hd.le]

/-- Old groups gain a younger neighbor and hence no new reserve
obligation. A newly accepted endpoint lies in the changed region. -/
theorem buffered [Finite V] (hd : 0 < d) (Z : Zone G s S B) (H : Buffered G l h d s)
    (width : B.card < h) (area : Area G A) (vis : ∀ i ∈ B, Sees G s A i)
    (fill : Fill G l S T d A c) (ts : T ⊆ S) (packed : Packed G l h d S T) :
    Buffered G l h d s' := by
  have F := N.frame Z H.toFrame width area vis
  refine N.toEdit.preserve hd Z H F ?_ ?_ ?_ (fun _ hx => N.reserve hd F fill ts hx)
    (fun _ hx => N.pack Z H fill ts packed hx)
  · intro z hz i hi
    obtain ⟨mem, gt⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_of_mem_insert_of_ne mem (H.age z hz |>.trans gt).ne', gt⟩
  · intro i hi x y p hp acc
    by_cases e : i = s.count
    · subst i
      have ys : y ∈ S := by
        rcases acc with h | ⟨_, h⟩
        · exact N.sub (N.mem H.toFrame h)
        · by_contra n
          rw [N.out _ n] at h
          exact (H.valid _ _ h).false
      exact .inr ⟨(Z.inside ys (hp.mono (N.low H.toFrame)).reverse).right,
        mem_insert_self _ _⟩
    left
    rcases acc with h | ⟨yf, h⟩
    · have ya : y ∉ A := fun h' => e (h.symm.trans (N.fresh_rank _ h'))
      exact .inl ((N.rank _ ya).symm.trans h)
    · obtain ⟨yo, ya⟩ := N.free yf
      refine .inr ⟨yo, ?_⟩
      by_cases ys : y ∈ S
      · rw [N.rest _ ys ya] at h
        rw [Z.bag _ ys]
        exact mem_of_mem_insert_of_ne h e
      · rwa [N.out _ ys] at h
  · exact fun _ h n => (n (mem_insert_of_mem h)).elim

end Birth

/-- Create a group whenever all bag entries are visible. -/
theorem Zone.birth [Fintype V] (Z : Zone G s S B) (H : Buffered G l h d s)
    (hl : Lengths G l) (hd : 0 < d) (ex : ¬ Minor (⊤ : SimpleGraph (Fin h)) G)
    (all : ∀ i ∈ B, Sees G s S i) :
    ∃ s' : Stage V, Buffered G l h d s' ∧ s'.count < s.count := by
  have width := Z.width_lt H.toFrame ex all
  obtain ⟨A, T, c, fill, ts, ne, vis, area, packed⟩ := Z.skeleton H.toFrame hl hd all
  have pos : 0 < s.count := (Z.ne.mono Z.sub).ncard_pos
  obtain ⟨s', E, names⟩ := Z.edit fill.sub (insert s.count B) (fun _ => s.count) c (fun _ _ => pos)
  have N : Birth s s' S A B c :=
    ⟨E, E.decreases ne, fun _ h => (names _ h).1, fun _ h => (names _ h).2⟩
  exact ⟨s', N.buffered hd Z H width area vis fill ts packed, N.less⟩

#print axioms Birth.positive_count
#print axioms Birth.mem
#print axioms Birth.low
#print axioms Birth.touching
#print axioms Birth.linked
#print axioms Birth.frame
#print axioms Birth.pack
#print axioms Birth.reserve
#print axioms Birth.buffered
#print axioms Zone.birth

end GNRS.Steiner
