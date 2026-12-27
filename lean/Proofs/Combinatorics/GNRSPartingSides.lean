import Proofs.Combinatorics.GNRSPartingCell
import Proofs.Combinatorics.GNRSSurgeryShapeStages

/-!
# Deleting a separator between two rings

A minimal separator X of the two gate rows lies in the common society
and misses the outer parts of both rings. Each side of X, restricted to
the common society, is a protected cell. If a vertex was deleted, now or
for the first strip, it is attached to both sides. For a vertex of X
this follows from the minimality of X. If X is empty the bypass of a
vertex deleted earlier is used.

This proves the stage `Parting` of the surgery.
-/

noncomputable section
open scoped Classical
namespace GNRS.Flat.ThreeCuts.Division
open SimpleGraph Disc Set Strip

variable {V : Type*} [Fintype V] {G P P' : SimpleGraph V}
    {Z K R J S D : Set V} {D₀ : Column.Rotation P} {D₁ : Column.Rotation P'}
    {n d a c n' d' a' c' k q : ℕ} {U : Channel P n d} {T : Channel P' n' d'}
    {f : Fin k → Fin n} {g : Fin k → Fin n'}
    {b : ThreeCuts G Z K R D₀ U a c q} {b' : ThreeCuts G Z J S D₁ T a' c' q}

/-- Every separator vertex lies on an edge path of the residual graph
starting at the ring, hence in any society containing both. -/
theorem paid (h : b.Division b' f g D) {T₂ : Set V} (sub : K ⊆ T₂)
    (ends : ∀ x y, G.Adj x y → y ∈ T₂) : D ⊆ T₂ := by
  intro z m
  obtain ⟨x,hx,y,_,Q,path,eq⟩ := h.test.path m
  have first := U.outgoing_sub b.large f hx
  exact propagate (P := fun v => v ∈ T₂) path.conn path.start
    (sub (b.gate.rim first).1) (fun u _ v _ e _ => ends u v e.1.1.1)
    (eq.superset (Set.mem_singleton z)).1

#print axioms paid
end GNRS.Flat.ThreeCuts.Division

namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Steiner Bend Strip

universe u
variable {V : Type u} [Fintype V]
variable {E : SimpleGraph V} {T Z S : Set V} {q m n d : ℕ} {f : Fin q → List V} {i : Fin q}
  {a : Active E T Z (f i) n d} {A : Surface S (Set.range f) m}
  {D : Column.Rotation a.P} {c e : ℕ}
  {h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel c).rim}
  {g : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel e).rim}
  {W K : Set V} {ℓ n₁ d₁ : ℕ}

namespace Twin
variable {tw : Twin a A h g W K ℓ n₁ d₁} {X : Set V} {p r c₁ q₁ : ℕ}
  {D₀ : Column.Rotation (tw.act 0).P} {D₁ : Column.Rotation (tw.act 1).P}
  {b : tw.Cut 0 D₀ r c₁ q₁} {b' : tw.Cut 1 D₁ r c₁ q₁}
  {x : Fin p → Fin (tw.cols 0)} {y : Fin p → Fin (tw.cols 1)}

/-- A path in the common graph which ends in the society stays there. -/
theorem society_via {B : Set V} {u v : V} (p : Via (internal tw.E₂ tw.T₂) B u v)
    (hv : v ∈ tw.T₂) : Via tw.E₂ (tw.T₂ ∩ B) u v := by
  obtain ⟨Q,sub,conn,hu,m⟩ := p
  refine ⟨Q,fun z hz => ⟨?_,sub hz⟩,conn.mono ?_,hu,m⟩
  · exact Disc.propagate (P := fun w => w ∈ tw.T₂) conn m hv (fun _ _ _ _ e _ => e.2.2) hz
  exact fun _ _ (e : (internal tw.E₂ tw.T₂).Adj _ _) => e.1

/-- The common graph is a part of the pressed graph. -/
theorem common_le : internal tw.E₂ tw.T₂ ≤ pressed E T W K := (tw.place 0).edges

/-- A deleted vertex attached to both sides, unless there is none. -/
theorem attached (dv : b.Division b' x y X) (none : W ∪ X ≠ ∅) :
    ∃ z ∈ W ∪ X, ∃ Q, Witness (internal tw.E₂ tw.T₂) (internal E T ⊔ pressed E T W K) z
      (Z ∪ W ∪ X) b.gate.society b'.gate.society
      (nodes ((tw.act 0).U.wheel r).rim) (nodes ((tw.act 1).U.wheel r).rim) Q := by
  rcases X.eq_empty_or_nonempty with rfl|⟨z,m⟩
  · rw [Set.union_empty] at none
    obtain ⟨z,m⟩ := Set.nonempty_iff_ne_empty.mpr none
    obtain ⟨u,v,Q,w⟩ := tw.bypass z m
    have conn (j : Fin 2) : ((internal tw.E₂ tw.T₂).induce (tw.act j).K).Connected :=
      (tw.act j).robust.1.mono fun _ _ e => (tw.act j).real e
    have w' := b.gate.earlier_witness b'.gate tw.dis (conn 0) (conn 1) w
    rw [show Z ∪ W ∪ (∅ : Set V) = Z ∪ W from Set.union_empty _]
    -- The graph of the bypass is contained in the graph required here.
    have le : internal tw.E₂ tw.T₂ ⊔ internal E T ≤ internal E T ⊔ pressed E T W K :=
      sup_le (common_le.trans le_sup_right) le_sup_left
    refine ⟨z,.inl m,nodes Q,{ w' with conn := w'.conn.mono fun s t e => ?_ }⟩
    exact e.imp_right fun e => ⟨le e.1,e.2⟩
  obtain ⟨Q,w⟩ := dv.witness (internal E T ⊔ pressed E T W K) m
  exact ⟨z,.inr m,Q,w⟩

/-- The two cells left after deleting the separator. -/
theorem halves {n₂ d₂ : ℕ} (dv : b.Division b' x y X) (many : n₂ ≤ n₁) (deep : r+d₂+3 ≤ d₁) :
    Nonempty (Halves tw X n₂ d₂) := by
  have pay : X ⊆ tw.T₂ := dv.paid (tw.act 0).sub fun _ _ e => e.2.2
  obtain ⟨B,B',al⟩ := dv.allocation tw.dis
  have out := Set.disjoint_union_right.mp (Set.disjoint_union_right.mp dv.outside).1
  have live : Disjoint B (Z ∪ W ∪ X) := Set.disjoint_left.mpr fun _ t => al.alive t
  have live' : Disjoint B' (Z ∪ W ∪ X) := Set.disjoint_left.mpr fun _ t => al.symm.alive t
  have d0 := tw.depth 0
  have d1 := tw.depth 1
  obtain ⟨u⟩ := tw.cell (C := tw.T₂ ∩ B) (s := tw.deep 0-(r+2)) b.low b.pos (by omega)
    (by omega) pay out.1 (fun _ t => ⟨(tw.act 0).sub t.1,al.first t⟩) Set.inter_subset_left
    (live.mono_left Set.inter_subset_right)
  obtain ⟨v⟩ := tw.cell (C := tw.T₂ ∩ B') (s := tw.deep 1-(r+2)) b'.low b'.pos (by omega)
    (by omega) pay out.2 (fun _ t => ⟨(tw.act 1).sub t.1,al.second t⟩) Set.inter_subset_left
    (live'.mono_left Set.inter_subset_right)
  refine ⟨{
    paid := pay
    off := Fin.forall_fin_two.mpr ⟨u.off,v.off⟩
    C := ![tw.T₂ ∩ B,tw.T₂ ∩ B']
    sub := Fin.forall_fin_two.mpr
      ⟨fun _ t => ⟨t.1,fun m => al.alive t.2 (.inr m)⟩,
        fun _ t => ⟨t.1,fun m => al.symm.alive t.2 (.inr m)⟩⟩
    apart := al.apart.mono Set.inter_subset_right Set.inter_subset_right
    cover := ?_
    cut := fun s hs t ht e => al.cut s hs.2 t ht.2 ⟨e,hs.1,ht.1⟩
    cols := tw.cols
    deep := fun j => tw.deep j-(r+2)
    act := Fin.cons u.act (Fin.cons v.act fun j => j.elim0)
    many := fun j => many.trans (tw.many j)
    depth := fun j => by have := tw.depth j; omega
    pick := fun _ => id
    inc := fun _ => strictMono_id
    base := fun j => tw.base j+(r+1)
    later := fun j => by omega
    inner := fun j => by have := tw.depth j; omega
    place := Fin.forall_fin_two.mpr ⟨u.place,v.place⟩
    blocks := Fin.forall_fin_two.mpr ⟨u.blocks,v.blocks⟩
    clear := Fin.forall_fin_two.mpr ⟨u.clear,v.clear⟩
    entry := ?_ }⟩
  · intro z hz
    by_cases dead : z ∈ Z ∪ W ∪ X
    · exact .inr dead
    exact .inl ((al.cover.superset dead).imp (fun t => ⟨hz,t⟩) fun t => ⟨hz,t⟩)
  by_cases none : W ∪ X = ∅
  · exact .inl none
  obtain ⟨z,hz,Q,w⟩ := attached dv none
  obtain ⟨⟨s,hs,es,o,ho,ps⟩,⟨t,ht,et,o',ho',pt⟩⟩ := w.both (common_le.trans le_sup_right)
    al (fun _ m => b.gate.rim m) fun _ m => b'.gate.rim m
  have ps := society_via ps ((tw.act 0).sub (b.gate.rim ho).1)
  have pt := society_via pt ((tw.act 1).sub (b'.gate.rim ho').1)
  exact .inr ⟨z,hz,Fin.forall_fin_two.mpr
    ⟨⟨s,ps.start,es,u.entry s o (fun k => (b.gate.society_iff.mp hs.2).resolve_left
        (not_not.mpr k)) ho ps⟩,
      ⟨t,pt.start,et,v.entry t o' (fun k => (b'.gate.society_iff.mp ht.2).resolve_left
        (not_not.mpr k)) ho' pt⟩⟩⟩

#print axioms society_via
#print axioms attached
#print axioms halves
end Twin

/-- S6. A separator of the two gate rows is deleted. -/
theorem parting (t ℓ s : ℕ) : Parting.{u} t ℓ s := by
  intro p r c₁ q₁ n₂ d₂
  refine ⟨n₂,r+d₂+3,?_⟩
  intro V _ G H S Z W K q m f cell net A i n d c e N M a D h g tw D₀ D₁ b b' x y X hN hM _ dv
  exact Twin.halves dv hN hM

#print axioms parting
end GNRS.Tiles
