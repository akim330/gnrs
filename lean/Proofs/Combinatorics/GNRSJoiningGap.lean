import Proofs.Combinatorics.GNRSJoiningPair

/-!
# The ring fills the gap between the two surfaces

The near surface is the union of the far surface and the ring around the
second strip. The two parts share the inner rim of the ring, and they
account for all edges. Conversely each edge of the ring lies in one of the
disks or in the compressed graph between them.
-/

noncomputable section
open scoped Classical
namespace GNRS.Flat
open SimpleGraph Disc Set Strip Function List Column Channel Tiles Depth.Strip Depth
  Depth.Surface
open Steiner (internal)

universe u
variable {V : Type u} [Fintype V]

section One
variable {G P : SimpleGraph V} {Z K R : Set V} {n d a c : ℕ} {D : Column.Rotation P}
  {U : Channel P n d} {l : Halo G Z K R D (U.wheel a).rim} {h : Halo G Z K R D (U.wheel c).rim}
  {conn : Biconnected P K} {p p' : V} {W : List V} {x y : V}

theorem _root_.GNRS.Tiles.Fork.core (f : Fork (l.sheet conn) (h.sheet conn) p p' W)
    (sub : h.core ⊆ l.core) : l.core = h.core ∪ (f.near ∪ f.rest) := by
  rw [f.cover]
  ext x
  constructor
  · intro m
    by_cases t : x ∈ h.core
    · exact .inl t
    exact .inr ⟨m,fun s => t s.1⟩
  exact fun m => m.elim (fun t => sub t) And.left

theorem _root_.GNRS.Tiles.Fork.split_edge (f : Fork (l.sheet conn) (h.sheet conn) p p' W)
    (sep : Disjoint (nodes (U.wheel a).rim) (nodes (U.wheel c).rim))
    (e : (l.sheet conn).graph.Adj x y) :
    (h.sheet conn).graph.Adj x y ∨ f.nearG.Adj x y ∨ f.restG.Adj x y := by
  by_cases t : (h.sheet conn).graph.Adj x y
  · exact .inl t
  have s : ((l.sheet conn).strip (h.sheet conn)).Adj x y := by
    rw [(l.sheet conn).strip_iff (h.sheet conn) sep,l.sheet_core,h.sheet_core,l.supported,
      h.supported]
    exact ⟨e,.inl t⟩
  rw [← f.tiles] at s
  exact .inr s

theorem _root_.GNRS.Tiles.Fork.rest_edge (f : Fork (l.sheet conn) (h.sheet conn) p p' W)
    (e : f.restG.Adj x y) : (l.sheet conn).graph.Adj x y := by
  have s : ((l.sheet conn).strip (h.sheet conn)).Adj x y := by
    rw [← f.tiles]; exact .inr e
  have := (l.sheet conn).strip_sub (h.sheet conn) s
  rwa [l.sheet_core,l.supported] at this
/-- The new inner boundary contains the long arc and both cuts. -/
theorem _root_.GNRS.Tiles.Fork.far_long (f : Fork (l.sheet conn)
    (h.sheet conn) p p' W) : nodes (Depth.segment f.j f.long f.i) ⊆ nodes f.far := by
  intro x m
  simp only [Depth.segment,Fork.far,mem_nodes,List.mem_cons,List.mem_append,List.mem_reverse,
    List.not_mem_nil,or_false] at m ⊢
  tauto

theorem _root_.GNRS.Tiles.Fork.far_cuts (f : Fork (l.sheet conn) (h.sheet conn) p p' W) :
    f.near ∩ f.rest ⊆ nodes f.far := by
  rw [f.meet]
  intro x m
  simp only [Depth.segment,Fork.far,Set.mem_union,mem_nodes,List.mem_cons,List.mem_append,
    List.mem_reverse,List.not_mem_nil,or_false] at m ⊢
  tauto

theorem _root_.GNRS.Tiles.Fork.mouth_cases (f : Fork (l.sheet conn) (h.sheet conn) p p' W)
    {a b : V} (m : x ∈ nodes (Depth.segment a W b)) :
    x ∈ nodes (Depth.segment f.u f.middle f.v) ∨ x ∈ nodes f.far ∨ x = a ∨ x = b := by
  have e : x ∈ W ↔ x ∈ f.before ++ f.u :: (f.middle ++ f.v :: f.after) := by
    exact iff_of_eq (congrArg (x ∈ ·) f.mouth)
  simp only [Depth.segment,Fork.far,mem_nodes,List.mem_cons,List.mem_append,List.mem_reverse,
    List.not_mem_nil,or_false,e] at m ⊢
  tauto

theorem _root_.GNRS.Tiles.Fork.mouth_sub (f : Fork (l.sheet conn) (h.sheet conn) p p' W)
    (a b : V) : nodes (Depth.segment f.u f.middle f.v) ⊆ nodes (Depth.segment a W b) := by
  intro x m
  have e : x ∈ W ↔ x ∈ f.before ++ f.u :: (f.middle ++ f.v :: f.after) := by
    exact iff_of_eq (congrArg (x ∈ ·) f.mouth)
  simp only [Depth.segment,mem_nodes,List.mem_cons,List.mem_append,
    List.not_mem_nil,or_false,e] at m ⊢
  tauto
end One

theorem regroup {V : Type*} {S a b n r n' r' A B C P : Set V} (e : A ∪ B ∪ C = P) :
    S ∪ (a ∪ (n ∪ r)) ∪ (b ∪ (n' ∪ r')) ∪ P =
      (S ∪ a ∪ b ∪ (n ∪ B ∪ n')) ∪ (r ∪ A ∪ r' ∪ C) := by
  subst e
  ac_rfl

/-- The parts of the inner rim of the ring. -/
theorem loop_rim_parts {V : Type*} (F F' P Q : List V) (a b c d : V) :
    let L := Depth.Strip.two c (F' ++ d :: (P.reverse ++ a :: F)) b Q
    nodes F ⊆ nodes L ∧ nodes F' ⊆ nodes L ∧ nodes (Depth.segment a P d) ⊆ nodes L ∧
      nodes (Depth.segment b Q c) ⊆ nodes L := by
  refine ⟨?_,?_,?_,?_⟩ <;> intro x m <;>
    simp only [Depth.segment,Depth.Strip.two,mem_nodes,List.mem_cons,List.mem_append,
      List.mem_reverse,List.not_mem_nil,or_false] at m ⊢ <;> tauto

variable {E₂ : SimpleGraph V} {T₂ Z S : Set V}
  {r₀ : Fin 2 → List V} {n d n' d' a c a' c' l k w₀ : ℕ}
  {A₀ : Active E₂ T₂ Z (r₀ 0) n d} {A₁ : Active E₂ T₂ Z (r₀ 1) n' d'}
  {D₀ : Column.Rotation A₀.P} {D₁ : Column.Rotation A₁.P}

namespace ThreeCuts.Second
variable {b : ThreeCuts (internal E₂ T₂) Z A₀.K (nodes A₀.L) D₀ A₀.U a c l}
  {b' : ThreeCuts (internal E₂ T₂) Z A₁.K (nodes A₁.L) D₁ A₁.U a' c' l}
  {σ : b.Second b' k w₀} {i j r r' : ℕ} {x y : V}
  {h : Halo (internal E₂ T₂) Z A₀.K (nodes A₀.L) D₀ (A₀.U.wheel r).rim}
  {h' : Halo (internal E₂ T₂) Z A₁.K (nodes A₁.L) D₁ (A₁.U.wheel r').rim}

theorem core_sub (b : ThreeCuts (internal E₂ T₂) Z A₀.K (nodes A₀.L) D₀ A₀.U a c l)
    (v : Oriented A₀.U r h) (ar : a+c < r) (rd : r < d) : h.core ⊆ b.active.core :=
  fun _ m => (v.strict b.nest b.mid (by have := b.pos; omega) ar rd.le m).1

theorem gap_area (v : Oriented A₀.U r h) (v' : Oriented A₁.U r' h') (ar : a+c < r)
    (ar' : a'+c' < r') (rd : r < d) (rd' : r' < d')
    (E : σ.Cut i j) (f : First E h A₀.robust) (f' : Last E h' A₁.robust) :
    S ∪ b.active.core ∪ b'.active.core ∪ σ.patch =
      (S ∪ h.core ∪ h'.core ∪ beamSet E f f') ∪ loopSet E f f' := by
  rw [f.core (core_sub b v ar rd),
    f'.core (fun _ m => (v'.strict b'.nest b'.mid (by have := b'.pos; omega) ar' rd'.le m).1)]
  exact regroup E.cover

theorem gap_edges (fr : σ.Framed) (ar : a+c < r) (ar' : a'+c' < r') (rd : r < d) (rd' : r' < d')
    (E : σ.Cut i j) (f : First E h A₀.robust) (f' : Last E h' A₁.robust)
    (e : ((b.active.sheet A₀.robust).graph.Adj x y ∨ (b'.active.sheet A₁.robust).graph.Adj x y) ∨
      (tile σ.net σ.patch (σ.box.box σ.X σ.Y).rim).Adj x y) :
    (((h.sheet A₀.robust).graph.Adj x y ∨ (h'.sheet A₁.robust).graph.Adj x y) ∨
      (beamGraph E f f').Adj x y) ∨ (loopGraph E f f').Adj x y := by
  have s₀ := A₀.U.apart (a+c) (by omega) r rd.le (by omega)
  have s₁ := A₁.U.apart (a'+c') (by omega) r' rd'.le (by omega)
  have disk (e : (b.active.sheet A₀.robust).graph.Adj x y ∨
      (b'.active.sheet A₁.robust).graph.Adj x y) :
      (((h.sheet A₀.robust).graph.Adj x y ∨ (h'.sheet A₁.robust).graph.Adj x y) ∨
        (beamGraph E f f').Adj x y) ∨ (loopGraph E f f').Adj x y := by
    rcases e with e | e
    · rcases f.split_edge s₀ e with e | e | e
      · exact .inl (.inl (.inl e))
      · exact .inl (.inr (.inl (.inl e)))
      exact .inr (.inl (.inl (.inl e)))
    rcases f'.split_edge s₁ e with e | e | e
    · exact .inl (.inl (.inr e))
    · exact .inl (.inr (.inr e))
    exact .inr (.inl (.inr e))
  rcases e with e | e
  · exact disk e
  rcases box_edge fr A₀.robust A₁.robust e with e | ⟨hx,hy,e⟩
  · exact disk e
  rcases E.edges hx hy e with t | t | t
  · exact .inr (.inl (.inl (.inr (.inl ⟨e,t⟩))))
  · exact .inl (.inr (.inl (.inr (.inl ⟨e,t⟩))))
  exact .inr (.inr (.inl ⟨e,t⟩))

/-- Each edge of the ring lies in a disk or in the compressed graph. -/
theorem loop_edge (fr : σ.Framed) (E : σ.Cut i j) (f : First E h A₀.robust)
    (f' : Last E h' A₁.robust) (e : (loopGraph E f f').Adj x y) :
    ((b.active.sheet A₀.robust).graph.Adj x y ∨ (b'.active.sheet A₁.robust).graph.Adj x y) ∨
      x ∈ σ.patch ∧ y ∈ σ.patch ∧ σ.net.Adj x y := by
  have up : σ.box.U = E.U₀ ++ σ.pin true i :: (E.U₁ ++ σ.pin true j :: E.U₂) := E.upper
  have lo : σ.box.O = E.O₂ ++ σ.pin false j :: (E.O₁ ++ σ.pin false i :: E.O₀) := E.lower
  obtain ⟨_,_,_,p,-,q⟩ := E.patches
  have first {x y : V} (n : Disc.Next E.leftBox.rim x y) :
      ((b.active.sheet A₀.robust).graph.Adj x y ∨ (b'.active.sheet A₁.robust).graph.Adj x y) ∨
        x ∈ σ.patch ∧ y ∈ σ.patch ∧ σ.net.Adj x y := by
    have hx := E.left_sub (p.inside n.left)
    have hy := E.left_sub (p.inside n.right)
    rcases (four_steps p.nd).mp n with (t | t) | (t | t)
    · refine .inl (.inl (σ.upper_step A₀.robust ?_))
      rw [up,split_segment]
      exact .inl t
    · refine .inl (.inr (σ.lower_step A₁.robust ?_))
      rw [lo,split_segment,split_segment]
      exact .inr (.inr t)
    · exact .inr ⟨hx,hy,t.rel E.left_line.chain⟩
    exact .inr ⟨hx,hy,t.rel fr.left.chain⟩
  have last {x y : V} (n : Disc.Next E.rightBox.rim x y) :
      ((b.active.sheet A₀.robust).graph.Adj x y ∨ (b'.active.sheet A₁.robust).graph.Adj x y) ∨
        x ∈ σ.patch ∧ y ∈ σ.patch ∧ σ.net.Adj x y := by
    have hx := E.right_sub (q.inside n.left)
    have hy := E.right_sub (q.inside n.right)
    rcases (four_steps q.nd).mp n with (t | t) | (t | t)
    · refine .inl (.inl (σ.upper_step A₀.robust ?_))
      rw [up,split_segment,split_segment]
      exact .inr (.inr t)
    · refine .inl (.inr (σ.lower_step A₁.robust ?_))
      rw [lo,split_segment]
      exact .inl t
    · exact .inr ⟨hx,hy,t.rel fr.right.chain⟩
    have back := step_back t
    rw [reverse_reverse] at back
    exact .inr ⟨hx,hy,(back.rel E.right_line.chain).symm⟩
  have turn {x y : V} (r : ((b.active.sheet A₀.robust).graph.Adj x y ∨
      (b'.active.sheet A₁.robust).graph.Adj x y) ∨ x ∈ σ.patch ∧ y ∈ σ.patch ∧ σ.net.Adj x y) :
      ((b.active.sheet A₀.robust).graph.Adj y x ∨ (b'.active.sheet A₁.robust).graph.Adj y x) ∨
        y ∈ σ.patch ∧ x ∈ σ.patch ∧ σ.net.Adj y x :=
    r.imp (Or.imp Adj.symm Adj.symm) fun r => ⟨r.2.1,r.1,r.2.2.symm⟩
  rcases e with ((e | e) | e) | e
  · exact .inl (.inl (f.rest_edge e))
  · rcases e with e | ⟨-,e | e⟩
    · exact .inr ⟨E.left_sub e.2.1,E.left_sub e.2.2,e.1⟩
    · exact first e
    exact turn (first e)
  · exact .inl (.inr (f'.rest_edge e))
  rcases e with e | ⟨-,e | e⟩
  · exact .inr ⟨E.right_sub e.2.1,E.right_sub e.2.2,e.1⟩
  · exact last e
  exact turn (last e)

/-- The far surface and the ring share the inner rim of the ring. -/
theorem gap_meet (dis : Disjoint A₀.K A₁.K) (pos : 0 < k) (fr : σ.Framed)
    (bare : S ∩ T₂ ⊆ h.core ∪ h'.core) (v : Oriented A₀.U r h) (v' : Oriented A₁.U r' h')
    (ar : a+c < r) (ar' : a'+c' < r') (rd : r < d) (rd' : r' < d')
    (E : σ.Cut i j) (f : First E h A₀.robust) (f' : Last E h' A₁.robust)
    (sub : nodes (loopRim E f f') ⊆ S ∪ h.core ∪ h'.core ∪ beamSet E f f')
    (sub' : nodes (loopRim E f f') ⊆ loopSet E f f') :
    (S ∪ h.core ∪ h'.core ∪ beamSet E f f') ∩ loopSet E f f' = nodes (loopRim E f f') := by
  apply Set.Subset.antisymm _ (Set.subset_inter sub sub')
  have apart := cores_apart dis b b'
  have core := core_sub b v ar rd
  have core' : h'.core ⊆ b'.active.core :=
    fun _ m => (v'.strict b'.nest b'.mid (by have := b'.pos; omega) ar' rd'.le m).1
  obtain ⟨⟨au,al⟩,⟨mu,ml⟩,⟨cu,cl⟩⟩ := mouths E dis pos
  -- Everything on the far side of a fork is on the rim.
  obtain ⟨far,far',left,right⟩ := loop_rim_parts f.far f'.far E.P E.Q (σ.pin true i)
    (σ.pin true j) (σ.pin false j) (σ.pin false i)
  change nodes f.far ⊆ nodes (loopRim E f f') at far
  change nodes f'.far ⊆ nodes (loopRim E f f') at far'
  change nodes E.leftPath ⊆ nodes (loopRim E f f') at left
  change nodes E.rightPath ⊆ nodes (loopRim E f f') at right
  have ends (x y : V) (X : List V) :
      x ∈ nodes (Depth.segment x X y) ∧ y ∈ nodes (Depth.segment x X y) := by
    simp [Depth.segment]
  have lng := f.far_long.trans far
  have lng' := f'.far_long.trans far'
  have cut := f.far_cuts.trans far
  have cut' := f'.far_cuts.trans far'
  -- The middle part meets the long sectors only next to the cuts.
  have mid : E.B ∩ f.rest ⊆ nodes (loopRim E f f') := by
    rintro x ⟨m,t⟩
    rcases f.mouth_cases (mu.subset ⟨rest_core f t,m⟩) with s | s | rfl | rfl
    · exact cut ⟨(f.top.symm.subset s).1,t⟩
    · exact far s
    · exact left (ends _ _ _).1
    exact right (ends _ _ _).1
  have mid' : E.B ∩ f'.rest ⊆ nodes (loopRim E f f') := by
    rintro x ⟨m,t⟩
    rcases f'.mouth_cases (ml.subset ⟨m,rest_core' f' t⟩) with s | s | rfl | rfl
    · exact cut' ⟨(f'.top.symm.subset s).1,t⟩
    · exact far' s
    · exact right (ends _ _ _).2
    exact left (ends _ _ _).2
  -- The short sectors do not reach the outer parts of the strip.
  have wall {X : Set V} (sX : X ⊆ σ.patch) (e : E.B ∩ X ⊆ nodes (loopRim E f f')) :
      f.near ∩ X ⊆ nodes (loopRim E f f') := fun x ⟨m,t⟩ =>
    e ⟨(mu.symm.subset (f.mouth_sub _ _
      (f.top.subset ⟨m,σ.on_upper (sX t) (near_core f m)⟩))).2,t⟩
  have wall' {X : Set V} (sX : X ⊆ σ.patch) (e : E.B ∩ X ⊆ nodes (loopRim E f f')) :
      f'.near ∩ X ⊆ nodes (loopRim E f f') := fun x ⟨m,t⟩ =>
    e ⟨(ml.symm.subset (f'.mouth_sub _ _
      (f'.top.subset ⟨m,σ.on_lower (sX t) (near_core' f' m)⟩))).1,t⟩
  have eA : E.B ∩ E.A ⊆ nodes (loopRim E f f') := by
    rw [Set.inter_comm,E.one]; exact left
  have eC : E.B ∩ E.C ⊆ nodes (loopRim E f f') := by rw [E.two]; exact right
  have deep {x : V} (m : x ∈ h.core ∪ h'.core) (t : x ∈ loopSet E f f') :
      x ∈ nodes (loopRim E f f') := by
    rcases m with m | m
    · rcases t with ((t | t) | t) | t
      · exact lng (f.rest_low.subset ⟨t,m⟩)
      · exact (Set.disjoint_left.mp (σ.deep_off v ar rd.le) m (E.left_sub t)).elim
      · exact (Set.disjoint_left.mp apart (core m) (rest_core' f' t)).elim
      exact (Set.disjoint_left.mp (σ.deep_off v ar rd.le) m (E.right_sub t)).elim
    rcases t with ((t | t) | t) | t
    · exact (Set.disjoint_left.mp apart (rest_core f t) (core' m)).elim
    · exact (Set.disjoint_left.mp (σ.deep_off' v' ar' rd'.le) m (E.left_sub t)).elim
    · exact lng' (f'.rest_low.subset ⟨t,m⟩)
    exact (Set.disjoint_left.mp (σ.deep_off' v' ar' rd'.le) m (E.right_sub t)).elim
  rintro x ⟨((m | m) | m) | m,t⟩
  · refine deep (bare ⟨m,?_⟩) t
    rcases t with ((t | t) | t) | t
    · exact A₀.sub (rest_core f t).1
    · exact patch_sub fr (E.left_sub t)
    · exact A₁.sub (rest_core' f' t).1
    exact patch_sub fr (E.right_sub t)
  · exact deep (.inl m) t
  · exact deep (.inr m) t
  rcases m with (m | m) | m
  · rcases t with ((t | t) | t) | t
    · exact cut ⟨m,t⟩
    · exact wall E.left_sub eA ⟨m,t⟩
    · exact (Set.disjoint_left.mp apart (near_core f m) (rest_core' f' t)).elim
    exact wall E.right_sub eC ⟨m,t⟩
  · rcases t with ((t | t) | t) | t
    · exact mid ⟨m,t⟩
    · exact eA ⟨m,t⟩
    · exact mid' ⟨m,t⟩
    exact eC ⟨m,t⟩
  rcases t with ((t | t) | t) | t
  · exact (Set.disjoint_left.mp apart (rest_core f t) (near_core' f' m)).elim
  · exact wall' E.left_sub eA ⟨m,t⟩
  · exact cut' ⟨m,t⟩
  exact wall' E.right_sub eC ⟨m,t⟩

#print axioms gap_area
#print axioms gap_edges
#print axioms loop_edge
#print axioms gap_meet
end ThreeCuts.Second
end GNRS.Flat
