import Proofs.Combinatorics.GNRSEarSafe

/-!
# Compressing the local cross-free society

The global society is robust, while the local one may have separations
of order three. The safety criterion near the ear guarantees that
compression keeps all vertices of the zone and their incident edges.
The surviving parts of the guards remain connected in the torso.
-/

noncomputable section
namespace GNRS.Ear
open SimpleGraph Disc Set List

variable {V I J : Type*} {G : SimpleGraph V} {S D X : Set V}
  {w : Arcs V} {L : List V} {T : I → Set V} {B : J → Set V} {k : ℕ}

/-- A cross-free local society protected against exits from its
central interval. The guards have endpoints on the outer arc Y. -/
structure Fence (G : SimpleGraph V) (S : Set V) (L : List V)
    (w : Arcs V) (D : Set V) (B : J → Set V) : Prop where
  nd : L.Nodup
  old : L ~r w.rim w.O
  rim : nodes L ⊆ S
  robust : Robust G S (nodes L)
  inner : w.W ≠ []
  sub : D ⊆ S
  inside : nodes (w.rim w.Y) ⊆ D
  contacts : nodes w.O ∩ D ⊆ nodes w.Y
  clear : Clear G D (w.rim w.Y)
  distinct : (w.rim w.Y).Nodup
  center : nodes w.core ⊆ D \ ⋃ i, B i
  buffers : Buffers G B
  arms : ∀ i, B i ⊆ D
  reach : ∀ i, (B i ∩ nodes w.Y).Nonempty
  safe : Safe G S D (nodes w.core) B

namespace Fence

variable (u : Fence G S L w D B)
include u

/-- The compressed local disk with its protecting set. -/
theorem gate [Finite V] :
    ∃ K, Gate G S L w (zone G D (nodes w.core) B) (torso G (D \ K)) K
      ((⋃ i, B i) ∩ K) := by
  obtain ⟨K,keep,sub,small,robust,clear⟩ := u.clear.compress u.inside
  have frame : Frame (torso G (D \ K)) K (w.rim w.Y) := ⟨u.distinct,keep,clear,robust⟩
  rw [w.rim_nodes] at keep
  have boundary : nodes L ∩ D ⊆ K := by
    rw [rotated_nodes u.old,w.rim_nodes]
    rintro x ⟨(c|o),d⟩
    · exact keep (.inl c)
    exact keep (.inr (u.contacts ⟨o,d⟩))
  have hit (i) : (B i ∩ K).Nonempty := by
    obtain ⟨x,b,m⟩ := u.reach i
    exact ⟨x,b,keep (.inr m)⟩
  let Z := zone G D (nodes w.core) B
  have kept (x) (hx : x ∈ Z) (y) (hy : y ∈ S) (e : G.Adj x y) : y ∈ K :=
    u.safe.keeps_edge u.sub small u.robust boundary u.buffers u.arms hit hx hy e
  have eq (x) (hx : x ∈ Z) (y) (_ : y ∈ K) : G.Adj x y ↔ (torso G (D \ K)).Adj x y := by
    refine ⟨torso_edge _,?_⟩
    rintro ⟨_,e|⟨A,s,b⟩⟩
    · exact e
    obtain ⟨z,az,xz⟩ := b.left
    exact ((s az).2 (kept _ hx _ (u.sub (s az).1) xz)).elim
  refine ⟨K,u.nd,u.old,u.rim,frame,u.inner,zone_starts _ u.center,?_,
    zone_kept u.sub (subset_union_left.trans keep) kept,sub.trans u.sub,?_,?_,kept,eq,?_⟩
  · exact fun _ h => u.contacts ⟨h.1,(zone_sub _ _ _ _ h.2).1⟩
  · exact fun _ h => ⟨h.2,fun z => (zone_sub _ _ _ _ z).2 h.1⟩
  · rintro x ⟨bx,kx⟩
    obtain ⟨i,ix⟩ := Set.mem_iUnion.mp bx
    obtain ⟨y,iy,yb⟩ := u.reach i
    have conn := project (u.arms i) (u.buffers i) (hit i)
    exact ⟨y,yb,Via.along conn (fun _ h => ⟨Set.mem_iUnion.mpr ⟨i,h.1⟩,h.2⟩)
      ⟨ix,kx⟩ ⟨iy,keep (.inr yb)⟩⟩
  intro x hx y ky e out
  have xy := (eq _ hx _ ky).mpr e
  exact ⟨by_contra fun n => out (bank_closed hx ⟨sub ky,n⟩ xy),ky⟩

/-- Buffer and chord vertices need only lie in D away from the guards.
Each such connected set here meets the core, so it lies in the zone. -/
theorem step [Finite V] [Fintype I] (seed : Seed G w (D \ ⋃ i, B i) X T)
    (hk : 4 ≤ k) (size : 2 * k + 2 ≤ Fintype.card I) : Step G S L k := by
  obtain ⟨K,g⟩ := u.gate
  have left : X ⊆ zone G D (nodes w.core) B :=
    fun _ hx => ⟨w.a,w.first,Via.along seed.conn seed.sub hx seed.left⟩
  have arms (i) : T i ⊆ zone G D (nodes w.core) B := by
    obtain ⟨y,ty,ay⟩ := (seed.spans i).1
    have core : y ∈ nodes w.core := by rw [w.core_nodes]; exact .inl (.inl ay)
    exact fun _ hx => ⟨y,core,Via.along (seed.buffers i) (seed.near i) hx ty⟩
  exact g.step ⟨left,seed.conn,seed.left,seed.right,seed.inside,seed.buffers,
    seed.spans,arms,seed.apart,seed.off⟩ hk size

end Fence

#print axioms Fence
#print axioms Fence.gate
#print axioms Fence.step
end GNRS.Ear
