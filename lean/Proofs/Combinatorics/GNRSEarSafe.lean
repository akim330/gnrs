import Proofs.Combinatorics.GNRSEarStep

/-!
# Small separations cannot reach the protected region

Suppose a connection in D starting from C has no edge out of D whenever
all guards it meets also meet a common set of at most three vertices.
Let K be a compression of D retaining every guard endpoint. Any component
of D outside K touching such a guard also has a port on that guard.
Thus a component touching the guard-free region near C has no edge out
of D. Robustness in the ambient graph now rules out the component.
-/

noncomputable section
namespace GNRS.Ear
open SimpleGraph Disc Set

variable {V I : Type*} {G : SimpleGraph V} {S D R C K A : Set V}
    {B : I → Set V} {x y : V}

/-- The part of D reached from C without touching a guard. -/
def zone (G : SimpleGraph V) (D C : Set V) (B : I → Set V) : Set V :=
  bank G (D \ ⋃ i, B i) C

/-- A connected set using only guards hit by three prescribed
vertices cannot directly leave the local graph. -/
def Safe (G : SimpleGraph V) (S D C : Set V) (B : I → Set V) : Prop :=
  ∀ A ⊆ D, (G.induce A).Connected → (A ∩ C).Nonempty →
    ∀ U : Set V, U.ncard ≤ 3 →
      (∀ i, (A ∩ B i).Nonempty → (U ∩ B i).Nonempty) →
        ∀ x ∈ A, ∀ y ∈ S, G.Adj x y → y ∈ D

lemma zone_sub (G : SimpleGraph V) (D C : Set V) (B : I → Set V) :
    zone G D C B ⊆ D \ ⋃ i, B i := bank_sub G _ _

lemma zone_starts (G : SimpleGraph V) (h : C ⊆ D \ ⋃ i, B i) : C ⊆ zone G D C B :=
  fun x hx => ⟨x,hx,Via.refl _ (h hx)⟩

lemma Safe.neighbor (h : Safe G S D C B) (zx : x ∈ zone G D C B)
    (sy : y ∈ S) (e : G.Adj x y) : y ∈ D := by
  obtain ⟨z,cz,P,p,c,px,pz⟩ := zx
  apply h P (p.trans sdiff_subset) c ⟨z,pz,cz⟩ ∅ (by simp) _ x px y sy e
  rintro i ⟨u,pu,bu⟩
  exact ((p pu).2 (Set.mem_iUnion.mpr ⟨i,bu⟩)).elim

/-- A guard through a discarded component must leave it through
one of the component's ports. -/
lemma guard_port (sub : A ⊆ D) (c : (G.induce A).Connected) (hit : (A ∩ K).Nonempty)
    (meet : (part G (D \ K) y ∩ A).Nonempty) :
    (ports G K (part G (D \ K) y) ∩ A).Nonempty := by
  obtain ⟨u,hu,au⟩ := meet
  obtain ⟨z,hz,v,⟨av,kv⟩,e⟩ := part_exit c
    (show u ∈ A \ K from ⟨au,(part_sub G _ _ hu).2⟩) hit
  have zz : z ∈ part G (D \ K) y :=
    Via.trans hu (Via.mono hz (sdiff_subset_sdiff_left sub))
  exact ⟨v,⟨kv,z,zz,e.symm⟩,av⟩

/-- No neighbor of the zone can disappear in a compression. -/
theorem Safe.keeps_edge [Finite V] (h : Safe G S D C B) (sub : D ⊆ S)
    (small : Small G D K) (robust : Robust G S R) (rim : R ∩ D ⊆ K)
    (arms : Buffers G B) (bd : ∀ i, B i ⊆ D) (hit : ∀ i, (B i ∩ K).Nonempty)
    (zx : x ∈ zone G D C B) (sy : y ∈ S) (e : G.Adj x y) : y ∈ K := by
  by_contra out
  have dy : y ∈ D \ K := ⟨h.neighbor zx sy e,out⟩
  obtain ⟨z,cz,P,p,c,px,pz⟩ := zx
  let A := part G (D \ K) y
  have ay : y ∈ A := mem_part _ dy
  have a : A ⊆ D \ K := part_sub G _ _
  have conn := part_connected G dy
  have size := small A a conn
  have inside : A ⊆ S \ R := fun _ u => ⟨sub (a u).1,fun r => (a u).2 (rim ⟨r,(a u).1⟩)⟩
  have joined := connected_induce_union c.preconnected conn.preconnected px ay e
  have reach (i) : ((P ∪ A) ∩ B i).Nonempty → (ports G K A ∩ B i).Nonempty := by
    rintro ⟨u,hu,bu⟩
    apply guard_port (bd i) (arms i) (hit i)
    exact ⟨u,hu.resolve_left (fun t => (p t).2 (Set.mem_iUnion.mpr ⟨i,bu⟩)),bu⟩
  have closed := h (P ∪ A) (union_subset (p.trans sdiff_subset) (a.trans sdiff_subset))
    joined ⟨z,.inl pz,cz⟩ _ size reach
  have few : ports G (S \ A) A ⊆ ports G K A := by
    rintro u ⟨⟨su,nu⟩,v,av,uv⟩
    have du := closed _ (.inr av) _ su uv.symm
    exact ⟨by_contra fun nk => nu (part_closed av ⟨du,nk⟩ uv.symm),v,av,uv⟩
  exact not_lt.mpr ((Set.ncard_le_ncard few).trans size) (robust A inside ⟨y,ay⟩)

lemma zone_kept (inside : D ⊆ S) (core : C ⊆ K)
    (edge : ∀ x ∈ zone G D C B, ∀ y ∈ S, G.Adj x y → y ∈ K) :
    zone G D C B ⊆ K := by
  intro x hx
  obtain ⟨y,cy,A,a,c,ax,ay⟩ := hx
  apply propagate c ay (core cy) _ ax
  intro u au v av uv _
  exact edge u ⟨y,cy,Via.along c a au ay⟩ v (inside (a av).1) uv

#print axioms zone
#print axioms Safe
#print axioms zone_sub
#print axioms zone_starts
#print axioms Safe.neighbor
#print axioms guard_port
#print axioms Safe.keeps_edge
#print axioms zone_kept
end GNRS.Ear
