import Proofs.Combinatorics.GNRSClosingExitFan

/-!
# The cut and its arms

The wheels 1, …, k+1 of the cell are the layers for the separator lemma
of Step 15. They lie inside row r-1, so the near side N of the cut is
separated from row r by a whole wheel. After the k vertices X of the
cut are deleted, no edge of the cell leaves N \ X.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Steiner Bend

universe u
variable {V : Type u} [Fintype V] {E : SimpleGraph V} {C Z : Set V} {M : List V} {n d r k : ℕ}

/-- The result of the search. N is the near side with its boundary X.
The arm i starts at the vertex w i of X and ends on a gate of row r. -/
structure Exits (b : Active E C Z M n d) {D : Column.Rotation b.P}
    (l : Halo (internal E C) Z b.K (nodes b.L) D (b.U.wheel r).rim) (y : V) (k : ℕ)
    (N X : Set V) (w : Fin k → V) (arm : Fin k → Set V) : Prop where
  inside : N ⊆ C ∩ l.coreᶜ
  conn : ((internal E C).induce N).Connected
  root : y ∈ N
  cut : X ⊆ N
  starts : Set.range w = X
  inj : Function.Injective w
  closed : ∀ u ∈ N \ X, ∀ v ∈ C, (internal E C).Adj u v → v ∈ N
  arms : ∀ i, arm i ⊆ C ∩ b.region l ∧ ((internal E C).induce (arm i)).Connected ∧
    arm i ∩ N = {w i} ∧ ∃ x, b.U.stop (r-1) x ∈ arm i
  apart : ∀ i j, i ≠ j → Disjoint (arm i) (arm j)

namespace Active
variable (b : Active E C Z M n d) {D : Column.Rotation b.P} (cuts : b.Cuts D)
  {l : Halo (internal E C) Z b.K (nodes b.L) D (b.U.wheel r).rim} (o : Oriented b.U r l)

omit [Fintype V] in
theorem wheel_conn (s : ℕ) :
    ((internal E C).induce (nodes (b.U.wheel s).rim)).Connected :=
  (b.U.wheel s).circuit.connected.mono fun _ _ e => b.real e

omit [Fintype V] in
theorem wheel_sub (s : ℕ) : nodes (b.U.wheel s).rim ⊆ b.K := by
  intro x m
  obtain ⟨_,_,_,e⟩ := (b.U.wheel s).circuit.adjacent m
  exact b.casing.ends ((b.U.wheel s).circuit.edge e)

include cuts o in
/-- The wheels before row r-1 are layers for the search graph. -/
theorem search_layers (live : ∀ ⦃x y⦄, (internal E C).Adj x y → x ∉ Z) (hr : k+3 ≤ r)
    (rd : r < d) (wide : k < n) {l₁ : Halo (internal E C) Z b.K (nodes b.L) D
      (b.U.wheel (r-1)).rim} (o₁ : Oriented b.U (r-1) l₁) {z y : V} (hz : z ∉ C) (hy : y ∈ C)
    (yo : y ∉ b.K ∨ y ∈ nodes b.L) :
    Fan.Layers (search E C (C ∩ b.region l) z y) z (Set.range (b.U.stop (r-1)))
      (C ∩ l₁.coreᶜ) ∅ (k+1) := by
  have yr : y ∈ C ∩ b.region l := ⟨hy,.inl (b.outer_free yo)⟩
  refine Fan.Layers.of_cuts (I := Fin (k+1)) (fun i => nodes (b.U.wheel (i+1)).rim)
    (by simp) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i j ne
    exact b.U.apart _ (by omega) _ (by omega) fun e => ne (Fin.ext (by omega))
  · intro i
    refine (b.wheel_conn (i+1)).mono fun p q e => .inl ⟨e,?_,?_⟩
    · exact ⟨b.sub (b.wheel_sub _ p.property),.inl (l.free (o.before _ (by omega)) p.property)⟩
    exact ⟨b.sub (b.wheel_sub _ q.property),.inl (l.free (o.before _ (by omega)) q.property)⟩
  · -- The columns are the spokes.
    intro i
    refine ⟨n,wide,?_⟩
    have path (x : Fin n) : ∃ p : (search E C (C ∩ b.region l) z y).Walk
        (b.U.stop (r-1) x) (b.U.stop (i+1-1) x),
        p.IsPath ∧ ∀ v ∈ p.support, v ∈ b.U.privatePath (i+1) r x := by
      have sub : b.U.privatePath (i+1) r x ⊆ C ∩ b.region l := fun v m =>
        ⟨b.sub (b.arm_ring (by omega) rd.le x m),b.arm_region o rd.le _ x m⟩
      refine Fan.path_within ⟨_,Set.Subset.rfl,?_,.inl rfl,
        private_first b.U (by omega) (by omega) rd.le x⟩
      exact (b.arm_conn (by omega) rd.le x).mono fun p q e =>
        .inl ⟨e,sub p.property,sub q.property⟩
    choose p hp using path
    refine ⟨_,_,p,fun x => ⟨⟨x,rfl⟩,b.U.stop_rim (by omega) (by omega) x,(hp x).1⟩,?_⟩
    intro x x' ne v hv hv'
    exact Set.disjoint_left.mp (b.U.private_dis (by omega) rd.le ne) ((hp x).2 v hv)
      ((hp x').2 v hv')
  · exact fun i m => hz (b.sub (b.wheel_sub _ m))
  · intro i
    refine (b.U.apart (i+1) (by omega) r rd.le (by omega)).mono_right ?_
    rintro _ ⟨x,rfl⟩
    exact b.U.stop_rim (by omega) rd.le x
  · exact fun i v m => ⟨b.sub (b.wheel_sub _ m),l₁.free (o₁.before _ (by omega)) m⟩
  -- A path to the far side crosses every wheel in between.
  intro i v hv q path
  have ne : v ≠ z := by
    rintro rfl
    rcases hv with ⟨x,hx⟩ | no
    · exact hz (hx ▸ b.sub (b.wheel_sub _ (b.U.stop_rim (by omega) rd.le x)))
    exact no (.inl rfl)
  by_contra miss
  push Not at miss
  obtain ⟨B,sub,_,conn,hyB,hvB,inR⟩ := search_tail hz yr q path ne
  obtain ⟨l',o'⟩ := cuts.nest.orient (i+1) (by omega) (by omega)
  have stay := b.outer_stay o' live conn hyB yo
    (Set.disjoint_left.mpr fun u m h' => miss u (sub h') m)
  apply stay hvB
  rcases hv with ⟨x,rfl⟩ | no
  · exact o'.behind cuts.nest (by omega) (by omega) rd.le (b.U.stop_rim (by omega) rd.le x)
  have inC := (inR hvB).1
  have : v ∈ l₁.core := by
    by_contra out
    exact no (.inr ⟨⟨inC,out⟩,id⟩)
  exact (o₁.strict cuts.nest o' (by omega) (by omega) (by omega) this).1

include cuts o in
/-- The exits around y inside row r. -/
theorem exits (live : ∀ ⦃x y⦄, (internal E C).Adj x y → x ∉ Z) (hk : 1 ≤ k) (hr : k+3 ≤ r)
    (rd : r < d) (wide : k < n) {z y : V} (hz : z ∉ C) (hy : y ∈ C)
    (yo : y ∉ b.K ∨ y ∈ nodes b.L)
    (join : ∃ u ∈ nodes b.L, ∃ Q ⊆ C, ((internal E C).induce Q).Connected ∧ y ∈ Q ∧ u ∈ Q ∧
      Q ∩ b.K ⊆ nodes b.L) :
    ∃ N X w arm, Exits b l y k N X w arm := by
  obtain ⟨l₁,o₁⟩ := cuts.nest.orient (r-1) (by omega) (by omega)
  have layers := b.search_layers cuts o live hr rd wide o₁ hz hy yo
  set G := search E C (C ∩ b.region l) z y with hG
  have zy : G.Adj z y := .inr ((edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩,fun e => hz (e ▸ hy)⟩)
  have yr : y ∈ C ∩ b.region l := ⟨hy,.inl (b.outer_free yo)⟩
  have gateC (x : Fin n) : b.U.stop (r-1) x ∈ C :=
    b.sub (b.wheel_sub _ (b.U.stop_rim (by omega) rd.le x))
  have path : ∃ p ∈ Set.range (b.U.stop (r-1)), G.Reachable z p := by
    obtain ⟨u,hu,Q,qC,conn,yQ,uQ,off⟩ := join
    have first : G.Reachable y u := by
      refine search_reach (fun v m => ⟨qC m,.inl (b.outer_free (l := l) ?_)⟩) conn yQ uQ
      by_cases k : v ∈ b.K
      · exact .inr (off ⟨m,k⟩)
      exact .inl k
    obtain ⟨p,hp,far⟩ := b.rim_reach o (z := z) (y := y) (by omega) rd.le (by omega) hu
    refine ⟨p,hp,zy.reachable.trans (first.trans (far.mono ?_))⟩
    exact sup_le_sup_right (fun _ _ e => ⟨e.1,⟨e.1.2.1,e.2.1⟩,⟨e.1.2.2,e.2.2⟩⟩) _
  have few : ¬ Fan.Direct G z (Set.range (b.U.stop (r-1))) (k+1) := by
    intro many
    obtain ⟨s,_,p,ends,dis⟩ := Fan.inside_of_direct layers.off many
    have eq (i) : s i = ⟨y,fun e => hz (e ▸ hy)⟩ :=
      Subtype.ext (search_leaf hz (ends i).1)
    have ne : (⟨0,by omega⟩ : Fin (k+1)) ≠ ⟨1,by omega⟩ := by simp
    refine dis _ _ ne (s ⟨0,by omega⟩) (Walk.start_mem_support _) ?_
    rw [eq ⟨0,by omega⟩,← eq ⟨1,by omega⟩]
    exact Walk.start_mem_support _
  obtain ⟨A,B,h,card,_,link,_⟩ := Fan.full_cut layers path few
  obtain ⟨near,_,step⟩ := layers.localize h.sep (by omega) h.apex.1 h.rim h.conn
  have zB : z ∉ B := h.apex.2
  have yA : y ∈ A := h.neighbors zy
  have yz : y ≠ z := fun e => hz (e ▸ hy)
  have inJ {v : V} (m : v ∈ A \ {z}) : v ∈ C ∩ l₁.coreᶜ := ((near m.1).resolve_left m.2).1
  have nest : l.core ⊆ l₁.core := fun _ m =>
    (o.strict cuts.nest o₁ (by omega) (by omega) rd.le m).1
  -- Read the linkage as disjoint connected sets.
  obtain ⟨s,t,p,ends,dis⟩ := link
  let w (i : Fin k) : V := s i
  let arm (i : Fin k) : Set V := Subtype.val '' {v | v ∈ (p i).support}
  have armB (i) : arm i ⊆ B := by
    rintro _ ⟨v,_,rfl⟩
    exact v.property
  have armz (i) : z ∉ arm i := fun m => zB (armB i m)
  have inj : Function.Injective w := by
    intro i j eq
    by_contra ne
    refine dis i j ne _ (p i).start_mem_support ?_
    rw [show s i = s j from Subtype.ext eq]
    exact (p j).start_mem_support
  have all : Set.range w = A ∩ B := by
    refine Set.eq_of_subset_of_ncard_le (Set.range_subset_iff.mpr fun i => (ends i).1) ?_
    rw [Set.ncard_range_of_injective inj,Nat.card_fin,card]
  have ac (i) : (G.induce (arm i)).Connected := by
    have c := ((p i).map (Embedding.induce B).toHom).connected_induce_support
    have eq : {v | v ∈ ((p i).map (Embedding.induce B).toHom).support} = arm i := by
      ext v
      simp only [Walk.support_map,List.mem_map,Set.mem_ofPred_eq,arm,Set.mem_image]
      rfl
    rwa [eq] at c
  have armC (i) : arm i ⊆ C ∩ b.region l := by
    intro v hv
    have gate : ((t i : B) : V) ∈ arm i := ⟨_,(p i).end_mem_support,rfl⟩
    by_cases eq : v = t i
    · obtain ⟨x,hx⟩ := (ends i).2.1
      rw [eq]
      refine ⟨?_,.inr ⟨x,hx⟩⟩
      have := gateC x
      rwa [hx] at this
    have nt : Nontrivial (arm i) := ⟨⟨v,hv⟩,⟨_,gate⟩,fun h => eq (congrArg Subtype.val h)⟩
    obtain ⟨u,e⟩ := (ac i).preconnected.exists_adj_of_nontrivial ⟨v,hv⟩
    exact (search_off e (ne_of_mem_of_not_mem hv (armz i))
      (ne_of_mem_of_not_mem u.property (armz i))).2.1
  refine ⟨A \ {z},A ∩ B,w,arm,?_,?_,⟨yA,yz⟩,?_,all,inj,?_,?_,?_⟩
  · exact fun v m => ⟨(inJ m).1,fun c => (inJ m).2 (nest c)⟩
  · -- Every vertex of A is joined to y after the leaf z is removed.
    refine induce_connected_of_patches y ⟨yA,yz⟩ fun {v} hv => ?_
    obtain ⟨q,hq,sub⟩ := Fan.path_within (Disc.Via.along h.conn Set.Subset.rfl h.apex.1 hv.1)
    obtain ⟨B',s',z',c,y',v',_⟩ := search_tail hz yr q hq hv.2
    exact ⟨B',fun u m => ⟨sub u (s' m),fun e => z' (e ▸ m)⟩,y',v',c.preconnected _ _⟩
  · exact fun v m => ⟨m.1,fun e => zB (e ▸ m.2)⟩
  · intro u hu v hv e
    have ju := inJ hu.1
    have out : v ∉ l.core := by
      intro m
      have strict := o.strict cuts.nest o₁ (by omega) (by omega) rd.le m
      exact ju.2 (l₁.disk.closed v strict.1
        (fun q => strict.2 (List.mem_iff_get.mpr q)) u (live e) e.symm).1
    have ad : G.Adj u v := .inl ⟨e,⟨ju.1,.inl fun c => ju.2 (nest c)⟩,⟨hv,.inl out⟩⟩
    refine ⟨?_,fun e' => hz (e' ▸ hv)⟩
    have cov : v ∈ A ∪ B := h.sep.cover.symm ▸ Set.mem_univ v
    by_contra no
    exact h.sep.apart u ⟨hu.1.1,fun hb => hu.2 ⟨hu.1.1,hb⟩⟩ v ⟨cov.resolve_left no,no⟩ ad
  · intro i
    refine ⟨armC i,?_,?_,?_⟩
    · refine (ac i).mono fun u v e => ?_
      have e' : G.Adj (u : V) v := e
      exact (search_off e' (ne_of_mem_of_not_mem u.property (armz i))
        (ne_of_mem_of_not_mem v.property (armz i))).1
    · apply Set.Subset.antisymm
      · rintro v ⟨hv,na⟩
        obtain ⟨j,rfl⟩ := all.superset ⟨na.1,armB i hv⟩
        by_contra ne
        obtain ⟨v',m,eq⟩ := hv
        refine dis i j (fun e => ne (by rw [e]; rfl)) v' m ?_
        rw [show v' = s j from Subtype.ext eq]
        exact (p j).start_mem_support
      rintro _ rfl
      exact ⟨⟨_,(p i).start_mem_support,rfl⟩,(ends i).1.1,
        fun e => zB (e ▸ (s i).property)⟩
    obtain ⟨x,hx⟩ := (ends i).2.1
    exact ⟨x,_,(p i).end_mem_support,hx.symm⟩
  intro i j ne
  apply Set.disjoint_left.mpr
  rintro _ ⟨v,m,rfl⟩ ⟨v',m',eq⟩
  obtain rfl : v' = v := Subtype.ext eq
  exact dis i j ne _ m m'

end Active

#print axioms Active.search_layers
#print axioms Active.exits
end GNRS.Tiles
