import Proofs.Combinatorics.GNRSEarSegments

/-!
# A first contact in a buffer with both endpoints unused

A connected buffer that meets the family contains a route from a
fresh rim point to one of the old paths. Keep the portion from the
last rim point to the first contact. The portion before the contact
is available for either type of rerouting.
-/

noncomputable section
namespace GNRS.Ear
open SimpleGraph Set

variable {V I : Type*} {G : SimpleGraph V} {S A B D K : Set V} {n : ℕ} {f : Fin n → V}
  {M : Bend.Family n} {p : Bend.Chord n} {U : Bend.Chord n → Set V}
  {T : I → Set V} {i : I} {x : V} {a b w : Fin n}

/-- The vertices used by all reserves together. -/
def used (M : Bend.Family n) (U : Bend.Chord n → Set V) : Set V :=
  {x | ∃ p ∈ M, x ∈ U p}

/-- The current matching has no marked vertex in A. -/
def Available (M : Bend.Family n) (f : Fin n → V) (A : Set V) : Prop :=
  ∀ i, Bend.Marked M i → f i ∉ A

/-- A connected piece B of A running from the new endpoint w up
to but excluding the vertex x of the old p-reserve. -/
structure Hit (G : SimpleGraph V) (f : Fin n → V) (M : Bend.Family n)
    (U : Bend.Chord n → Set V) (A : Set V) (p : Bend.Chord n)
    (w : Fin n) (x : V) (B : Set V) : Prop where
  member : p ∈ M
  free : Available M f A
  reserve : x ∈ U p
  point : x ∈ A
  sub : B ⊆ A
  conn : (G.induce B).Connected
  ends : ∀ t, f t ∈ B ↔ t = w
  untouched : Disjoint B (used M U)
  last : ∃ v ∈ B, G.Adj x v

lemma Routes.hit (r : Routes G S f M U) (inj : Function.Injective f)
    (conn : (G.induce A).Connected) (free : Available M f A)
    (start : (A ∩ Set.range f).Nonempty) (stop : (A ∩ used M U).Nonempty) :
    ∃ p w x B, Hit G f M U A p w x B := by
  let R := Set.range f
  let Z := used M U
  have apart : Disjoint (A ∩ R) Z := by
    rw [Set.disjoint_left]
    rintro _ ⟨h,⟨t,rfl⟩⟩ ⟨q,hq,k⟩
    exact free t ⟨q,hq,((r.route _ hq).ends t).mp k⟩ h
  obtain ⟨u,au,ru⟩ := start
  obtain ⟨v,av,zv⟩ := stop
  have cover : A ∩ (R ∪ Z) ⊆ (A ∩ R) ∪ Z :=
    fun _ h => h.2.imp_left fun t => ⟨h.1,t⟩
  obtain ⟨_,⟨h,_,⟨w,rfl⟩⟩,x,⟨ax,zx⟩,link⟩ := Disc.transition (X := A ∩ R)
    (Y := Z) conn ⟨au,au,ru⟩ ⟨av,zv⟩ apart cover
  obtain ⟨p,hp,xp⟩ := zx
  let L := (R \ {f w}) ∪ Z
  have off : f w ∉ L := by
    rintro (k|k)
    · exact k.2 rfl
    · exact free w ⟨_,k.choose_spec.1,
        ((r.route _ k.choose_spec.1).ends _).mp k.choose_spec.2⟩ h
  obtain ⟨B,s,c,k,t⟩ := link.symm.leg (show L ⊆ R ∪ Z from
    Set.union_subset_union sdiff_subset Set.Subset.rfl) h off
  refine ⟨p,w,x,B,hp,free,xp,ax,s.trans sdiff_subset,c,?_,
    Set.disjoint_left.mpr (fun _ b z => (s b).2 (.inr z)),t⟩
  intro j
  exact ⟨fun m => inj (by_contra fun ne => (s m).2 (.inl ⟨⟨j,rfl⟩,ne⟩)),
    fun e => e ▸ k⟩

namespace Hit

lemma fresh (h : Hit G f M U A p w x B) : ¬ Bend.Marked M w :=
  fun m => h.free w m (h.sub ((h.ends w).mpr rfl))

lemma avoid (h : Hit G f M U A p w x B) (s : K ⊆ U p) (r : Routes G S f M U) :
    ∀ q ∈ M.erase p, Disjoint (K ∪ B) (U q) := by
  intro q hq
  obtain ⟨ne,m⟩ := Finset.mem_erase.mp hq
  exact Set.disjoint_union_left.mpr
    ⟨(r.disjoint _ h.member _ m ne.symm).mono_left s,
      h.untouched.mono_right (show U q ⊆ used M U from fun _ v => ⟨q,m,v⟩)⟩

/-- The old segment and the new approach meet by the final edge
of the approach. That edge lies entirely inside the buffer. -/
lemma attach (h : Hit G f M U (T i) p w x B) (sub : T i ⊆ S)
    (old : Route G S f p (U p)) (pair : p = {a,b}) (no : f b ∉ K)
    (k : Segment G (U p) D (f a) x K) :
    Route (prune G T D) S f {a,w} (K ∪ B) := by
  obtain ⟨v,hv,e⟩ := h.last
  have c := connected_induce_union (prune_connected (T := T) k.small k.conn).preconnected
    (buffer_connected h.sub h.conn).preconnected k.contact hv
    (buffer_edge h.point (h.sub hv) e)
  refine ⟨union_subset (k.sub.trans old.sub) (h.sub.trans sub),c,?_⟩
  intro z
  have one : f z ∈ K ↔ z = a := by
    refine ⟨?_,fun e => e ▸ k.start⟩
    intro hz
    have m := (old.ends z).mp (k.sub hz)
    rw [pair,Finset.mem_insert,Finset.mem_singleton] at m
    exact m.resolve_right (fun e => no (e ▸ hz))
  rw [Set.mem_union,one,h.ends,Finset.mem_insert,Finset.mem_singleton]

end Hit

#print axioms used
#print axioms Available
#print axioms Hit
#print axioms Routes.hit
#print axioms Hit.fresh
#print axioms Hit.avoid
#print axioms Hit.attach
end GNRS.Ear
