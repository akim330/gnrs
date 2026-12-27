import Proofs.Combinatorics.GNRSEarSafe

/-!
# Extending a protected local compression to the whole society

The host need not remain robust after a bounded deletion.
Keep a local compression only in those discarded components touching
the desired patch. The guard property shows that all their ports
really are local. This gives the same torso edges at the patch in
the ambient graph.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Ear Set

variable {V I : Type*} {G : SimpleGraph V} {S D C K T R A : Set V}
    {B : I → Set V} {x y : V}

/-- Components of the local discarded set touching the patch T. -/
def removed (G : SimpleGraph V) (D K T : Set V) : Set V :=
  {v | ∃ x ∈ T, ∃ y, G.Adj x y ∧ Via G (D \ K) y v}

lemma removed_sub (G : SimpleGraph V) (D K T : Set V) : removed G D K T ⊆ D \ K := by
  rintro _ ⟨_,_,_,_,p⟩
  exact p.finish

lemma removed_step (h : x ∈ removed G D K T) (hy : y ∈ D \ K) (e : G.Adj x y) :
    y ∈ removed G D K T := by
  obtain ⟨a,ha,b,u,p⟩ := h
  exact ⟨a,ha,b,u,p.step hy e⟩

/-- Follow from the patch along the whole removed component.
Each guard met on this journey must meet one of its three ports. -/
lemma removed_closed (safe : Safe G S D C B) (small : Small G D K)
    (bd : ∀ i, B i ⊆ D) (arms : Buffers G B) (hit : ∀ i, (B i ∩ K).Nonempty)
    (near : T ⊆ zone G D C B) (hx : x ∈ removed G D K T)
    (sy : y ∈ S) (e : G.Adj x y) : y ∈ D := by
  obtain ⟨u,tu,v,uv,vx⟩ := hx
  obtain ⟨z,cz,P,p,c,pu,pz⟩ := near tu
  let A := part G (D \ K) v
  have av : v ∈ A := mem_part _ vx.start
  have a : A ⊆ D \ K := part_sub G _ _
  have conn := part_connected G vx.start
  have joined := connected_induce_union c.preconnected conn.preconnected pu av uv
  have reach (i) : ((P ∪ A) ∩ B i).Nonempty → (ports G K A ∩ B i).Nonempty := by
    rintro ⟨t,h,bt⟩
    apply guard_port (bd i) (arms i) (hit i)
    exact ⟨t,h.resolve_left (fun r => (p r).2 (Set.mem_iUnion.mpr ⟨i,bt⟩)),bt⟩
  exact safe (P ∪ A) (union_subset (p.trans sdiff_subset) (a.trans sdiff_subset))
    joined ⟨z,.inl pz,cz⟩ _ (small _ a conn) reach x (.inr vx) y sy e

/-- Every retained neighbor of a discarded vertex is a local port. -/
lemma removed_port (closed : ∀ x ∈ removed G D K T, ∀ y ∈ S, G.Adj x y → y ∈ D)
    (hx : x ∈ removed G D K T) (sy : y ∈ S \ removed G D K T)
    (e : G.Adj x y) : y ∈ K :=
  by_contra fun nk => sy.2 (removed_step hx ⟨closed _ hx _ sy.1 e,nk⟩ e)

lemma removed_small [Finite V] (small : Small G D K)
    (closed : ∀ x ∈ removed G D K T, ∀ y ∈ S, G.Adj x y → y ∈ D) :
    Small G S (S \ removed G D K T) := by
  intro A sub conn
  have rem : A ⊆ removed G D K T := fun _ h =>
    by_contra fun n => (sub h).2 ⟨(sub h).1,n⟩
  have few : ports G (S \ removed G D K T) A ⊆ ports G K A := by
    rintro x ⟨sx,y,hy,e⟩
    exact ⟨removed_port closed (rem hy) sx e.symm,y,hy,e⟩
  exact (Set.ncard_le_ncard few).trans (small _ (rem.trans (removed_sub _ _ _ _)) conn)

/-- A local compression K of D can be used at T in a global
compression A which leaves all vertices of S outside D in place. -/
structure Transfer (G : SimpleGraph V) (S D K T A : Set V) : Prop where
  keeps : K ⊆ A
  keeps_out : S \ D ⊆ A
  inside : A ⊆ S
  small : Small G S A
  same : ∀ x ∈ T, ∀ y ∈ A,
    (torso G (S \ A)).Adj x y ↔ y ∈ K ∧ (torso G (D \ K)).Adj x y

theorem transfer [Finite V] (safe : Safe G S D C B) (sub : D ⊆ S)
    (inside : K ⊆ D) (small : Small G D K)
    (bd : ∀ i, B i ⊆ D) (arms : Buffers G B) (hit : ∀ i, (B i ∩ K).Nonempty)
    (near : T ⊆ zone G D C B) : ∃ A, Transfer G S D K T A := by
  let Y := removed G D K T
  have closed : ∀ x ∈ Y, ∀ y ∈ S, G.Adj x y → y ∈ D :=
    fun _ hx _ hy => removed_closed safe small bd arms hit near hx hy
  have yd : Y ⊆ D \ K := removed_sub _ _ _ _
  have sy : Y ⊆ S := (yd.trans sdiff_subset).trans sub
  refine ⟨S \ Y,fun _ h => ⟨sub (inside h),fun t => (yd t).2 h⟩,
    fun _ h => ⟨h.1,fun t => h.2 (yd t).1⟩,sdiff_subset,removed_small small closed,?_⟩
  have eq : S \ (S \ Y) = Y := Set.Subset.antisymm
    (fun _ h => by_contra fun n => h.2 ⟨h.1,n⟩) (fun _ h => ⟨sy h,fun t => t.2 h⟩)
  rw [eq]
  intro x hx y hy
  constructor
  · intro e
    refine ⟨?_,e.ne,e.2.mono yd⟩
    rcases e.2 with edge|⟨P,p,c⟩
    · have dy := safe.neighbor (near hx) hy.1 edge
      exact by_contra fun nk => hy.2 ⟨x,hx,y,edge,Via.refl _ ⟨dy,nk⟩⟩
    obtain ⟨v,m,r⟩ := c.right
    exact removed_port closed (p m) hy r.symm
  rintro ⟨_,ne,e|⟨P,p,c⟩⟩
  · exact torso_edge _ e
  obtain ⟨v,hv,r⟩ := c.left
  exact ⟨ne,.inr ⟨P,fun _ m => ⟨x,hx,v,r,Via.along c.conn p hv m⟩,c⟩⟩

#print axioms removed
#print axioms removed_sub
#print axioms removed_step
#print axioms removed_closed
#print axioms removed_port
#print axioms removed_small
#print axioms Transfer
#print axioms transfer
end GNRS.Strip
