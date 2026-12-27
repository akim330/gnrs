module

public import Proofs.Combinatorics.GNRSTilesActiveCuts
public import Proofs.Combinatorics.GNRSTilesCross
public import Proofs.Combinatorics.GNRSTilesSlide
public import Proofs.Combinatorics.GNRSDiscEmbedding

/-!
# A cross at the bare rim is also a cross inside every row

If the society inside row i of a protected cell has no cross, it can be
drawn in a disk after dropping pieces with at most three attachments.
The ring between row i and the bare rim is planar. Gluing the ring to the
disk gives a drawing with the bare rim on the boundary. Hence there is no
cross at the bare rim either: two disjoint connected sets of the cell
leave disjoint connected traces on the drawn vertices.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace GNRS.Disc
open SimpleGraph Set

variable {V : Type*} {G J : SimpleGraph V} {A S : Set V}

/-- The trace on S of a connected set A is connected in every graph which
has the edges of G on S and joins the attachments of all pieces of A
off S. -/
theorem traced (c : (G.induce A).Connected) (meet : (A ∩ S).Nonempty)
    (edge : ∀ x ∈ A ∩ S, ∀ y ∈ A ∩ S, G.Adj x y → J.Adj x y)
    (link : ∀ x ∈ A ∩ S, ∀ y ∈ A ∩ S, x ≠ y → ∀ B ⊆ A \ S, Body G x y B → J.Adj x y) :
    (J.induce (A ∩ S)).Connected := by
  obtain ⟨o,ho⟩ := meet
  refine Via.gather ho fun y hy => ?_
  -- Off S we remember the piece containing the vertex and one attachment.
  let P (z : V) : Prop := (z ∈ S → Via J (A ∩ S) o z) ∧ (z ∉ S →
    ∃ s ∈ A ∩ S, Via J (A ∩ S) o s ∧
      ∃ B ⊆ A \ S, (G.induce B).Connected ∧ z ∈ B ∧ ∃ u ∈ B, G.Adj s u)
  have step : ∀ u ∈ A, ∀ v ∈ A, G.Adj u v → P u → P v := by
    rintro u hu v hv e ⟨on,off⟩
    by_cases su : u ∈ S
    · have p := on su
      refine ⟨fun sv => p.step ⟨hv,sv⟩ (edge u ⟨hu,su⟩ v ⟨hv,sv⟩ e),fun sv => ?_⟩
      exact ⟨u,⟨hu,su⟩,p,{v},Set.singleton_subset_iff.mpr ⟨hv,sv⟩,point G v,rfl,v,rfl,e⟩
    obtain ⟨s,hs,p,B,sub,cb,ub,w,wb,sw⟩ := off su
    refine ⟨fun sv => ?_,fun sv => ?_⟩
    · by_cases eq : s = v
      · exact eq ▸ p
      exact p.step ⟨hv,sv⟩ (link s hs v ⟨hv,sv⟩ eq B sub ⟨cb,⟨w,wb,sw⟩,⟨u,ub,e.symm⟩⟩)
    exact ⟨s,hs,p,insert v B,Set.insert_subset ⟨hv,sv⟩ sub,insert_connected cb ub e.symm,
      .inl rfl,w,.inr wb,sw⟩
  have start : P o := ⟨fun _ => Via.refl J ho,fun h => (h ho.2).elim⟩
  exact (propagate (P := P) c ho.1 start step hy.1).1 hy.2
end GNRS.Disc

namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Steiner

universe u
variable {V : Type u} [Fintype V] {E : SimpleGraph V} {M : List V} {T Z : Set V} {n d i : ℕ}

namespace Active
variable (a : Active E T Z M n d) {D : Rotation a.P}

/-- Without a cross inside row i there is none at the bare rim. -/
theorem no_cross (b : a.Cuts D)
    (h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel i).rim) (hi : 0 < i) (ub : i < d)
    (live : ∀ x y, (internal E T).Adj x y → x ∉ Z)
    (flat : Clear h.rest (T ∩ h.society) (a.U.wheel i).rim) : Clear (internal E T) T M := by
  have ring := (b.layer i hi ub h).1
  have near := a.available h b hi ub
  obtain ⟨K₁,rim,sub,_,F,patch⟩ := (indexed h.cycle.nd flat).patch
    (fun _ _ e => h.cycle.nd.get_inj_iff.mp e) (fun j => near (List.get_mem _ j)) h.cycle.long
  rw [List.ofFn_get] at patch
  have rim : nodes (a.U.wheel i).rim ⊆ K₁ := fun x m => by
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp m
    exact rim ⟨j,rfl⟩
  have meet : K₁ ∩ h.core = nodes (a.U.wheel i).rim := Set.Subset.antisymm
    (fun x m => (h.society_iff.mp (sub m.1).2).resolve_left (not_not.mpr m.2))
    fun x m => ⟨rim m,h.rim m⟩
  let disk : Surface K₁ {(a.U.wheel i).rim} 1 := Polygons.initial patch
  obtain ⟨C,edges⟩ := disk.slide_one ring meet
  let J := tile (torso h.rest ((T ∩ h.society) \ K₁)) K₁ (a.U.wheel i).rim ⊔
    (h.sheet a.robust).graph
  have drawn : Disk J (K₁ ∪ h.core) M := ⟨ring.separate.second,ring.separate.tall,C,
    fun x y => (edges x y).trans (or_congr (sides patch) Iff.rfl)⟩
  have clear := (drawn.no_cross Set.univ).clear
  rw [List.ofFn_get] at clear
  -- The trace of a connected set of the cell in the drawing.
  have trace {A : Set V} (sa : A ⊆ T) (ca : ((internal E T).induce A).Connected) {x : V}
      (hx : x ∈ A) (hM : x ∈ M) : (J.induce (A ∩ (K₁ ∪ h.core))).Connected := by
    have alive : ∀ y ∈ A, y ∉ Z := fun y hy => Disc.propagate (P := fun y => y ∉ Z) ca hx
      (Set.disjoint_left.mp a.casing.clean (a.ring.swap.inside hM))
      (fun u _ v _ e _ => live v u e.symm) hy
    refine traced ca ⟨x,hx,.inr (ring.swap.inside hM)⟩ ?_ ?_
    · intro x hx y hy e
      by_cases c : h.closed.Adj x y
      · exact .inr ((h.sheet_adj a.robust).mpr (.inl c))
      have r : h.rest.Adj x y := ⟨⟨e,fun m => c m.1⟩,alive x hx.1,alive y hy.1⟩
      have on {z} (m : z ∈ K₁ ∪ h.core) (s : z ∈ h.society) : z ∈ K₁ := m.elim id
        fun m => rim ((h.society_iff.mp s).resolve_left (not_not.mpr m))
      exact .inl (.inl ⟨torso_edge _ r,on hx.2 (h.before r),on hy.2 (h.before r.symm)⟩)
    intro x hx y hy ne B sb body
    have out {u} (hu : u ∈ B) : u ∉ h.core := fun m => (sb hu).2 (.inr m)
    have lift {u v} (hu : u ∈ B) (hv : v ∈ A) (e : (internal E T).Adj u v) : h.rest.Adj u v :=
      h.outside_edge (out hu) e (alive u (sb hu).1) (alive v hv)
    have side {z} (hz : z ∈ A ∩ (K₁ ∪ h.core)) (t : ∃ u ∈ B, (internal E T).Adj z u) :
        z ∈ K₁ ∧ ∃ u ∈ B, h.rest.Adj z u := by
      obtain ⟨u,hu,e⟩ := t
      have r := (lift hu hz.1 e.symm).symm
      exact ⟨hz.2.elim id fun m => rim ((h.society_iff.mp (h.before r)).resolve_left
        (not_not.mpr m)),u,hu,r⟩
    obtain ⟨xk,xb⟩ := side hx body.left
    obtain ⟨yk,yb⟩ := side hy body.right
    refine .inl (.inl ⟨⟨ne,.inr ⟨B,?_,⟨?_,xb,yb⟩⟩⟩,xk,yk⟩)
    · exact fun u hu => ⟨⟨sa (sb hu).1,h.society_iff.mpr (.inl (out hu))⟩,
        fun m => (sb hu).2 (.inl m)⟩
    exact body.conn.mono fun u v e => lift u.property (sb v.property).1 e
  intro p q r s order ⟨A,B,sa,sb,ca,cb,dis,pa,ra,qb,tb⟩
  have on (x) (m : x ∈ [p,q,r,s]) : x ∈ M := order.subset m
  have core (x) (m : x ∈ M) : x ∈ K₁ ∪ h.core := .inr (ring.swap.inside m)
  exact clear order ⟨_,_,Set.subset_univ _,Set.subset_univ _,
    trace sa ca pa (on p (by simp)),trace sb cb qb (on q (by simp)),
    dis.mono Set.inter_subset_left Set.inter_subset_left,
    ⟨pa,core p (on p (by simp))⟩,⟨ra,core r (on r (by simp))⟩,
    ⟨qb,core q (on q (by simp))⟩,⟨tb,core s (on s (by simp))⟩⟩
end Active
end GNRS.Tiles
