import Proofs.Combinatorics.GNRSExtractingBase
import Proofs.Combinatorics.GNRSSurgeryShapeStrip
import Proofs.Combinatorics.GNRSTilesMarks

/-!
# From the search graph to the compressed cell

A strip is found in a search graph H which has extra edges behind row c.
Between vertices of the society it has exactly the edges of the residual
graph. The strip comes with a set A of retained vertices, and W is
deleted. In the cell we keep A together with the whole core of row c.

The compressed graph of the cell and the torso in the search graph then
agree on the strip. So the disk and its bars are also valid in the
compressed cell.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph List Disc Column Depth Depth.Surface Round Flat Steiner Bend Strip

universe u
variable {V : Type u}

section General
variable {G H : SimpleGraph V} {S C : Set V} {L : List V} {x y : V}

theorem robust_agree [Finite V] {R : Set V} (e : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y ↔ H.Adj x y)
    (h : Disc.Robust G S R) : Disc.Robust H S R := by
  intro A sub ne
  refine (h A sub ne).trans_le (Set.ncard_le_ncard ?_)
  rintro x ⟨m,y,hy,adj⟩
  exact ⟨m,y,hy,(e x m.1 y (sub hy).1).mp adj⟩

/-- A disk frame only uses edges between its own vertices. -/
theorem frame_agree [Finite V] (e : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y ↔ H.Adj x y)
    (h : Disc.Frame G S L) : Disc.Frame H S L := by
  refine ⟨h.nd,h.inside,?_,robust_agree e h.robust⟩
  rintro a b c d s ⟨A,B,sa,sb,ca,cb,rest⟩
  exact h.clear s ⟨A,B,sa,sb,
    ca.mono fun u v m => (e _ (sa u.property) _ (sa v.property)).mpr m,
    cb.mono fun u v m => (e _ (sb u.property) _ (sb v.property)).mpr m,rest⟩

theorem Ladder.agree [Finite V] {d : Corners V} {l r : ℕ} {pin : Bool → ℕ → V}
    {bar : ℕ → Set V} (e : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y ↔ H.Adj x y)
    (h : Ladder G S d l r pin bar) : Ladder H S d l r pin bar :=
  { h with
    frame := frame_agree e h.frame
    thread := fun t lt tr => by
      have q := h.thread t lt tr
      exact { q with conn := q.conn.mono fun u v m =>
        (e _ (q.sub u.property) _ (q.sub v.property)).mp m } }

/-- In a connected set with two vertices every vertex has an edge. -/
theorem touched (c : (G.induce C).Connected) (hx : x ∈ C) (hy : y ∈ C) (ne : x ≠ y)
    {z : V} (hz : z ∈ C) : ∃ w ∈ C, G.Adj z w := by
  have : Nontrivial C := ⟨⟨x,hx⟩,⟨y,hy⟩,fun e => ne (congrArg Subtype.val e)⟩
  obtain ⟨⟨w,hw⟩,e⟩ := c.preconnected.exists_adj_of_nontrivial ⟨z,hz⟩
  exact ⟨w,hw,e⟩

end General

variable [Fintype V] {E H : SimpleGraph V} {M : List V} {T Z W A T₀ : Set V} {n d c : ℕ}
  {a : Active E T Z M n d} {D : Column.Rotation a.P}
  {h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel c).rim}
  {box : Corners V} {X Y : List V} {F : Set (List V)}

/-- H and the residual graph have the same edges in the society, and W is
a set of deleted vertices outside the core of row c. -/
structure Hosts (a : Active E T Z M n d) {D : Column.Rotation a.P}
    (h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel c).rim)
    (H : SimpleGraph V) (W : Set V) : Prop where
  le : h.rest ≤ H
  back : ∀ ⦃x y⦄, x ∈ h.society → y ∈ h.society → H.Adj x y → h.rest.Adj x y
  live : ∀ ⦃x y⦄, (internal E T).Adj x y → x ∉ Z
  paid : W ⊆ T
  off : Disjoint h.core W

namespace Hosts
variable (g : Hosts a h H W)
  (e : Insert H h.society (nodes (a.U.wheel c).rim) W box A T₀ X Y F)

theorem core_cell (h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel c).rim) :
    h.core ⊆ T := fun _ m => a.sub m.1

include e in
theorem active : A ⊆ h.society := fun _ m => (e.sub m).1

include g e in
/-- The kept vertices inside row c. -/
theorem kept : (A ∩ T ∪ h.core) ∩ h.society = A ∩ T := by
  ext x
  constructor
  · rintro ⟨m | m,s⟩
    · exact m
    have r := (h.society_iff.mp s).resolve_left (fun k => k m)
    exact ⟨e.retain ⟨r,Set.disjoint_left.mp g.off m⟩,core_cell h m⟩
  exact fun m => ⟨.inl m,(e.sub m.1).1⟩

include g e in
theorem shrink : Shrink E T W (A ∩ T ∪ h.core) := by
  refine ⟨g.paid,Set.union_subset Set.inter_subset_right (core_cell h),
    Set.disjoint_union_left.mpr ⟨Set.disjoint_left.mpr fun _ m => (e.sub m.1).2,g.off⟩,?_⟩
  intro P sub conn
  by_cases meet : (P ∩ W).Nonempty
  · -- A deleted vertex has no edges, so it is the whole piece.
    obtain ⟨z,hz,w⟩ := meet
    have none : ports (internal E (T \ W)) (A ∩ T ∪ h.core) P = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro x ⟨_,y,hy,adj⟩
      have eq : y = z := by
        by_contra ne
        obtain ⟨v,_,f⟩ := touched conn hy hz ne hz
        exact f.2.1.2 w
      exact adj.2.2.2 (eq ▸ w)
    rw [none,Set.ncard_empty]
    omega
  have out : ∀ x ∈ P, x ∉ h.core := fun x m k => (sub m).2 (.inr k)
  have step : ∀ x ∈ P, ∀ y, E.Adj x y → y ∈ T → h.rest.Adj x y := by
    intro x m y adj hy
    have f : (internal E T).Adj x y := ⟨adj,(sub m).1,hy⟩
    exact h.outside_edge (out x m) f (g.live f) (g.live f.symm)
  have place : P ⊆ (h.society \ W) \ A := fun x m =>
    ⟨⟨h.society_iff.mpr (.inl (out x m)),fun w => meet ⟨x,m,w⟩⟩,
      fun k => (sub m).2 (.inl ⟨k,(sub m).1⟩)⟩
  refine (Set.ncard_le_ncard ?_).trans (e.small P place
    (conn.mono (show (internal E (T \ W)).induce P ≤ H.induce P from
      fun u v f => g.le (step _ u.property _ f.1 (sub v.property).1))))
  rintro x ⟨_,y,hy,f⟩
  have r := step y hy x f.1.symm f.2.1.1
  have s := h.before r.symm
  refine ⟨?_,y,hy,g.le r.symm⟩
  have k : x ∈ (A ∩ T ∪ h.core) ∩ h.society := ⟨by assumption,s⟩
  rw [g.kept e] at k
  exact k.1

include g in
/-- An edge of H inside the society lies in the cell. -/
theorem cell {x y : V} (hx : x ∈ h.society) (hy : y ∈ h.society) (f : H.Adj x y) : x ∈ T :=
  (g.back hx hy f).1.1.2.1

include g e in
/-- On the kept vertices the two compressions have the same edges. -/
theorem agree {x y : V} (hx : x ∈ A ∩ T) (hy : y ∈ A ∩ T) :
    (torso H ((h.society \ W) \ A)).Adj x y ↔
      (pressed h.rest (T ∩ h.society) W ((A ∩ T ∪ h.core) ∩ h.society)).Adj x y := by
  have sub : A ∩ T ⊆ T ∩ h.society := fun v m => ⟨m.2,(e.sub m.1).1⟩
  have off : Disjoint (A ∩ T) W := Set.disjoint_left.mpr fun _ m => (e.sub m.1).2
  rw [g.kept e,pressed_iff sub off hx hy]
  have sx := (e.sub hx.1).1
  have sy := (e.sub hy.1).1
  constructor
  · rintro ⟨ne,f | ⟨C,hC,b⟩⟩
    · exact ⟨ne,.inl (g.back sx sy f)⟩
    have low : C ⊆ h.society := fun v m => (hC m).1.1
    obtain ⟨u,hu,l⟩ := b.left
    obtain ⟨v,hv,r⟩ := b.right
    have b' : Body (internal E T) x y C := by
      have real {p q : V} (hp : p ∈ h.society) (hq : q ∈ h.society) (f : H.Adj p q) :
          (internal E T).Adj p q := (g.back hp hq f).1.1
      exact ⟨b.conn.mono (show H.induce C ≤ (internal E T).induce C from
        fun p q f => real (low p.property) (low q.property) f),
        ⟨u,hu,real sx (low hu) l⟩,⟨v,hv,real sy (low hv) r⟩⟩
    refine ⟨ne,.inr ⟨C,fun z m => ⟨⟨⟨body_live b' m,low m⟩,(hC m).1.2⟩,fun k => (hC m).2 k.1⟩,
      b.conn.mono (show H.induce C ≤ h.rest.induce C from
        fun p q f => g.back (low p.property) (low q.property) f),
      ⟨u,hu,g.back sx (low hu) l⟩,⟨v,hv,g.back sy (low hv) r⟩⟩⟩
  rintro ⟨ne,f | ⟨C,hC,b⟩⟩
  · exact ⟨ne,.inl (g.le f)⟩
  obtain ⟨u,hu,l⟩ := b.left
  obtain ⟨v,hv,r⟩ := b.right
  exact ⟨ne,.inr ⟨C,fun z m => ⟨⟨(hC m).1.1.2,(hC m).1.2⟩,fun k => (hC m).2 ⟨k,(hC m).1.1.1⟩⟩,
    b.conn.mono (show h.rest.induce C ≤ H.induce C from fun p q f => g.le f),
    ⟨u,hu,g.le l⟩,⟨v,hv,g.le r⟩⟩⟩

include g e in
/-- Every vertex of the strip has an edge, so it lies in the cell. -/
theorem strip_cell : T₀ ⊆ A ∩ T := by
  intro x hx
  refine ⟨e.disk.sub hx,?_⟩
  have sx : x ∈ h.society := (e.sub (e.disk.sub hx)).1
  have low : T₀ ⊆ h.society := fun _ m => (e.sub (e.disk.sub m)).1
  -- A torso edge at x comes from an edge of H at x inside the society.
  have edge : ∀ y ∈ T₀, (torso H ((h.society \ W) \ A)).Adj x y → x ∈ T := by
    rintro y hy ⟨_,f | ⟨C,hC,b⟩⟩
    · exact g.cell sx (low hy) f
    obtain ⟨u,hu,l⟩ := b.left
    exact g.cell sx (hC hu).1.1 l
  have side : ∀ {p q : V} {P : List V}, Line (torso H ((h.society \ W) \ A)) p q P →
      p ≠ q → nodes P ⊆ T₀ → x ∈ P → x ∈ T := by
    intro p q P l ne sub m
    obtain ⟨y,hy,f⟩ := touched (chain_connected l.chain (List.ne_nil_of_mem m)) l.start l.finish
      ne m
    exact edge y (sub hy) f
  have nd := e.disk.frame.nd
  have ins := e.disk.frame.inside
  by_cases k : x ∈ nodes (box.patch X Y)
  · rw [box.patch_nodes] at k ins
    rcases k with k | k
    · exact core_cell h (h.rim (e.meet.symm.subset k).2)
    have fr : box.fronts X Y ⊆ T₀ := Set.subset_union_right.trans ins
    rcases k with k | k
    · refine side e.disk.right ?_ (Set.subset_union_left.trans fr) k
      rintro eq
      simp [Corners.patch,Depth.Strip.four,List.nodup_append,eq] at nd
    refine side e.disk.left ?_ (Set.subset_union_right.trans fr) k
    rintro eq
    simp [Corners.patch,Depth.Strip.four,List.nodup_append,eq] at nd
  -- An interior vertex has at least four neighbours.
  have many := e.disk.frame.robust {x} (Set.singleton_subset_iff.mpr ⟨hx,k⟩) ⟨x,rfl⟩
  obtain ⟨y,⟨hy,_⟩,z,rfl,f⟩ := Set.nonempty_of_ncard_ne_zero (Nat.zero_lt_of_lt many).ne'
  exact edge y hy f.symm

variable {w l k : ℕ} {pin : Bool → ℕ → V} {bar : ℕ → Set V}

include g e in
/-- The strip as a rung of the compressed society. -/
def rung (r : Ladder (torso H ((h.society \ W) \ A)) T₀ (box.box X Y) l (l+k+1) pin bar)
    (ha : box.a = pin true l) (hb : box.b = pin true (l+k+1))
    (hc : box.c = pin false (l+k+1)) (hr : box.r = pin false l) :
    Rung (pressed h.rest (T ∩ h.society) W ((A ∩ T ∪ h.core) ∩ h.society))
      ((A ∩ T ∪ h.core) ∩ h.society) (nodes (a.U.wheel c).rim) l k pin bar where
  box := box
  T := T₀
  X := X
  Y := Y
  ladder := r.agree fun _ hx _ hy => g.agree e (g.strip_cell e hx) (g.strip_cell e hy)
  sub := by rw [g.kept e]; exact g.strip_cell e
  meet := e.meet
  exit x hx y hy f := by
    have m : y ∈ A ∩ T := g.kept e ▸ hy.1
    exact e.disk.exit x hx y ⟨m.1,hy.2⟩ ((g.agree e (g.strip_cell e hx) m).mpr f)
  a := ha
  b := hb
  c := hc
  r := hr

#print axioms robust_agree
#print axioms frame_agree
#print axioms Ladder.agree
#print axioms touched
#print axioms core_cell
#print axioms active
#print axioms cell
#print axioms kept
#print axioms shrink
#print axioms agree
#print axioms strip_cell
#print axioms rung

end Hosts
end GNRS.Tiles
