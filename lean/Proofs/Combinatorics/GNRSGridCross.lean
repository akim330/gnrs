module

public import Proofs.Combinatorics.GNRSGridTarget

/-!
# Representatives of a grid model and intact crosses

Choose one representative in each branch of the first row. A separator
of order less than the side length misses an entire row and an entire
column. Every intact column meets that row, so all intact columns lie in
the same open side. Only columns hit by the separator can contribute
representatives to the other closed side.
-/

@[expose] public section

namespace GNRS.Grid.Model
open SimpleGraph

universe u
variable {V : Type u} {G : SimpleGraph V} {n : ℕ} {A B : Set V}

/-- A property closed under taking one step holds throughout a
preconnected graph as soon as it holds at one vertex. -/
private lemma spread {X : Type*} {H : SimpleGraph X} (conn : H.Preconnected)
    (P : X → Prop) (next : ∀ x y, H.Adj x y → P x → P y) {x : X} (hx : P x) :
    ∀ y, P y := by
  intro y
  obtain ⟨p⟩ := conn x y
  induction p with
  | nil => exact hx
  | cons edge _ ih => exact ih (next _ _ edge hx)

/-- A step from an open side remains there if its endpoint is off
the separator. -/
private lemma step (sep : Separation G A B) {x y : V} (edge : G.Adj x y)
    (start : x ∈ A \ B) (safe : y ∉ A ∩ B) : y ∈ A \ B := by
  have cov : y ∈ A ∪ B := sep.cover.symm ▸ Set.mem_univ y
  have left : y ∈ A := by
    by_contra no
    exact sep.apart x start y ⟨cov.resolve_left no,no⟩ edge
  exact ⟨left,fun h => safe ⟨left,h⟩⟩

variable (M : Model G n)

/-- All vertices of an intact branch containing one vertex in an
open side stay on that side, by connectedness of the branch. -/
private lemma fill_branch (sep : Separation G A B) (z : Fin n × Fin n)
    (safe : ∀ x ∈ M.branch z, x ∉ A ∩ B) {x : V} (hx : x ∈ M.branch z)
    (side : x ∈ A \ B) : M.branch z ⊆ A \ B := by
  have all := spread (M.connected z).preconnected (fun v => v.val ∈ A \ B)
    (fun _ w edge h => step sep edge h (safe _ w.property)) (x := ⟨x,hx⟩) side
  exact fun y hy => all ⟨y,hy⟩

/-- This applies to either a row or a column. The grid edges cross
between consecutive branch sets and the path graph is preconnected. -/
private lemma fill_line (sep : Separation G A B) (f : Fin n → Fin n × Fin n)
    (edges : ∀ a b, (pathGraph n).Adj a b → (square n).Adj (f a) (f b))
    (safe : ∀ t, ∀ x ∈ M.branch (f t), x ∉ A ∩ B) (s : Fin n)
    (seed : M.branch (f s) ⊆ A \ B) : ∀ t, M.branch (f t) ⊆ A \ B := by
  refine spread (preconnected_pathGraph n) (fun t => M.branch (f t) ⊆ A \ B)
    ?_ (x := s) seed
  intro a b adj initial
  obtain ⟨x,hx,y,hy,edge⟩ := M.edge _ _ (edges a b adj)
  exact M.fill_branch sep _ (safe b) hy (step sep edge (initial hx) (safe b y hy))

/-- Label branch vertices by their grid position, padding unused
vertices with an arbitrary label. Disjointness makes this unambiguous. -/
private lemma labels (z₀ : Fin n × Fin n) :
    ∃ label : V → Fin n × Fin n, ∀ z, ∀ x ∈ M.branch z, label x = z := by
  classical
  refine ⟨fun x => if h : ∃ z, x ∈ M.branch z then h.choose else z₀,?_⟩
  intro z x hx
  have h : ∃ z, x ∈ M.branch z := ⟨z,hx⟩
  simp only [dite_eq_left h]
  exact Classical.byContradiction fun ne =>
    Set.disjoint_left.mp (M.disjoint _ _ ne) h.choose_spec hx

variable [Fintype V]

/-- A separator of fewer than `n` vertices misses at least one of
the `n` possible coordinate values. -/
private lemma missed {D : Set V} (small : D.ncard < n) (f : V → Fin n) :
    ∃ i, i ∉ f '' D := by
  by_contra! full
  have le := (Set.ncard_le_ncard (show Set.univ ⊆ f '' D from fun x _ => full x)).trans
    Set.ncard_image_le
  rw [Set.ncard_univ,Nat.card_fin] at le
  exact small.not_ge le

/-- Once a single point of the intact row is placed on the left,
all intact columns are left too. Each representative on the closed
right side must come from one of the other columns. -/
private lemma aligned (sep : Separation G A B) (small : (A ∩ B).ncard < n)
    (a : Fin n → V) (r : Fin n) (rep : ∀ j, a j ∈ M.branch (r,j))
    (col : V → Fin n) (label : ∀ i j, ∀ x ∈ M.branch (i,j), col x = j)
    (i : Fin n) (safe : ∀ t, ∀ x ∈ M.branch (i,t), x ∉ A ∩ B)
    {x : V} (hx : x ∈ M.branch (i,r)) (left : x ∈ A \ B) :
    (Set.range a ∩ B).ncard ≤ (A ∩ B).ncard ∧
      ∃ j, (∀ t, M.branch (i,t) ⊆ A \ B) ∧ (∀ t, M.branch (t,j) ⊆ A \ B) := by
  have row : ∀ t, M.branch (i,t) ⊆ A \ B :=
    M.fill_line sep (fun t => (i,t)) (fun _ _ e => boxProd_adj_right.mpr e)
      safe r (M.fill_branch sep _ (safe r) hx left)
  have column (j : Fin n) (miss : j ∉ col '' (A ∩ B)) : ∀ t, M.branch (t,j) ⊆ A \ B :=
    M.fill_line sep (fun t => (t,j)) (fun _ _ e => boxProd_adj_left.mpr e)
      (fun t y hy h => miss ⟨y,h,label t j y hy⟩) i (row j)
  have sub : Set.range a ∩ B ⊆ a '' (col '' (A ∩ B)) := by
    rintro _ ⟨⟨j,rfl⟩,hb⟩
    exact ⟨j,Classical.byContradiction (fun miss => (column j miss r (rep j)).2 hb),rfl⟩
  obtain ⟨j,hj⟩ := missed small col
  exact ⟨(Set.ncard_le_ncard sub).trans (le_trans Set.ncard_image_le Set.ncard_image_le),
    j,row,column j hj⟩

/-- Pick the side containing an intact row. If it is the right
side, keep the intact cross too for the subsequent control argument. -/
private lemma dichotomy (a : Fin n → V) (r : Fin n) (rep : ∀ j, a j ∈ M.branch (r,j))
    (sep : Separation G A B) (small : (A ∩ B).ncard < n) :
    (Set.range a ∩ B).ncard ≤ (A ∩ B).ncard ∨
      ((Set.range a ∩ A).ncard ≤ (A ∩ B).ncard ∧
        ∃ i j, (∀ t, M.branch (i,t) ⊆ B \ A) ∧ (∀ t, M.branch (t,j) ⊆ B \ A)) := by
  obtain ⟨label,good⟩ := M.labels (r,r)
  obtain ⟨i,miss⟩ := missed small (fun x => (label x).1)
  have safe (t : Fin n) (x : V) (hx : x ∈ M.branch (i,t)) : x ∉ A ∩ B :=
    fun h => miss ⟨x,h,congrArg Prod.fst (good _ _ hx)⟩
  let col (x : V) := (label x).2
  have correct (s t : Fin n) (x : V) (hx : x ∈ M.branch (s,t)) : col x = t :=
    congrArg Prod.snd (good _ _ hx)
  obtain ⟨⟨x,hx⟩⟩ := (M.connected (i,r)).nonempty
  have cov : x ∈ A ∪ B := sep.cover.symm ▸ Set.mem_univ x
  rcases cov with ha | hb
  · have left : x ∈ A \ B := ⟨ha,fun h => safe r x hx ⟨ha,h⟩⟩
    exact Or.inl (M.aligned sep small a r rep col correct i safe hx left).1
  have right : x ∈ B \ A := ⟨hb,fun h => safe r x hx ⟨h,hb⟩⟩
  have swap : Separation G B A :=
    ⟨(Set.union_comm B A).trans sep.cover,fun x hx y hy e => sep.apart y hy x hx e.symm⟩
  rw [Set.inter_comm A B] at small safe
  have out := M.aligned swap small a r rep col correct i safe hx right
  rw [Set.inter_comm B A] at out
  exact Or.inr ⟨out.1,i,out.2⟩

/-- Representatives of the branches in row zero form a well-linked
set. For a separation of order `s < n`, either an intact cross lies
in the open second side or the first side contains at least `n - s`
representatives. -/
theorem representatives {V : Type u} [Fintype V] {G : SimpleGraph V} {n : ℕ}
    (M : Model G n) (pos : 0 < n) :
    ∃ Y : Set V, Y.ncard = n ∧ WellLinked G Y ∧
      ∀ A B, Separation G A B → (A ∩ B).ncard < n →
        (∃ i j : Fin n, (∀ t, M.branch (i,t) ⊆ B \ A) ∧
          (∀ t, M.branch (t,j) ⊆ B \ A)) ∨
        n ≤ (Y ∩ A).ncard + (A ∩ B).ncard := by
  let r : Fin n := ⟨0,pos⟩
  have inhabited (j : Fin n) : (M.branch (r,j)).Nonempty := by
    obtain ⟨⟨x,hx⟩⟩ := (M.connected (r,j)).nonempty
    exact ⟨x,hx⟩
  choose a rep using inhabited
  have inj : Function.Injective a := by
    intro i j eq
    by_contra ne
    have diff : (r,i) ≠ (r,j) := fun e => ne (congrArg Prod.snd e)
    exact Set.disjoint_left.mp (M.disjoint _ _ diff) (rep i) (eq.symm ▸ rep j)
  have size : (Set.range a).ncard = n := (Set.ncard_range_of_injective inj).trans (Nat.card_fin n)
  refine ⟨Set.range a,size,?_,?_⟩
  · intro A B sep large
    rcases M.dichotomy a r rep sep (by omega) with few | ⟨few,_⟩
    · exact Or.inr few
    · exact Or.inl few
  intro A B sep small
  rcases M.dichotomy a r rep sep small with few | ⟨_,cross⟩
  · right
    have cover : Set.range a ⊆ (Set.range a ∩ A) ∪ (Set.range a ∩ B) := by
      rw [← Set.inter_union_distrib_left,sep.cover,Set.inter_univ]
    exact size.ge.trans ((Set.ncard_le_ncard cover).trans
      ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left few _)))
  · exact Or.inl cross
end GNRS.Grid.Model
