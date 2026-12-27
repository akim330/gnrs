import Proofs.Combinatorics.GNRSAugmentBasic
import Proofs.Combinatorics.GNRSAugmentRerouteSplice
import Proofs.Combinatorics.GNRSGridInterfaces

/-!
# Linkage input and spare path for leap augmentation

A grid linkage asks only for its endpoints to lie in the prescribed
sets. Trim each member inside its own support to ensure it has a
unique terminal. At the end we trim the spare arm at both ends and
extract an actual simple path in the original graph.
-/

namespace GNRS.Augment
open SimpleGraph Set Disc

variable {V : Type*} {G : SimpleGraph V} {S X Y A : Set V} {m : ℕ}

/-- A simple path with exactly its designated endpoints in the two
terminal sets. A shared vertex can give a path of length zero. -/
def Spare (G : SimpleGraph V) (S X Y A : Set V) : Prop :=
  ∃ x ∈ X, ∃ y ∈ Y, ∃ p : G.Walk x y, p.IsPath ∧ A = {z | z ∈ p.support} ∧
    A ⊆ S ∧ A ∩ X = {x} ∧ A ∩ Y = {y}

/-- Retain a prescribed vertex while cutting at the first encounter
with a given set. In particular this works if the vertex itself is the
first encounter. -/
lemma trim {y : V} (conn : (G.induce A).Connected) (hy : y ∈ A)
    (hit : (A ∩ X).Nonempty) :
    ∃ B ⊆ A, ∃ x ∈ X, (G.induce B).Connected ∧ y ∈ B ∧ B ∩ X = {x} := by
  obtain ⟨x,C,hx,line,sub,away⟩ := Reroute.contact conn hy hit
  refine ⟨_,sub,x,hx,line.conn,line.finish,?_⟩
  ext z
  rw [mem_inter_iff,mem_nodes,List.mem_cons,mem_singleton_iff]
  exact ⟨fun h => h.1.resolve_right (Set.disjoint_left.mp away h.2),
    fun e => ⟨.inl e,e.symm ▸ hx⟩⟩

/-- A connected reserve meeting both sets contains a spare path. The
first cut keeps one vertex of Y. The second keeps the surviving
vertex of X. Neither later restriction can introduce new contacts. -/
theorem spare (conn : (G.induce A).Connected) (sub : A ⊆ S)
    (hx : (A ∩ X).Nonempty) (hy : (A ∩ Y).Nonempty) :
    ∃ B ⊆ A, Spare G S X Y B := by
  obtain ⟨v,hv,vy⟩ := hy
  obtain ⟨D,da,x,xX,cd,vd,xd⟩ := trim conn hv hx
  have hd : x ∈ D := (show x ∈ D ∩ X by rw [xd]; exact rfl).1
  obtain ⟨E,ed,y,yY,ce,xe,ye⟩ := trim cd hd (show (D ∩ Y).Nonempty from ⟨v,vd,vy⟩)
  have he : y ∈ E := (show y ∈ E ∩ Y by rw [ye]; exact rfl).1
  obtain ⟨p,path⟩ := ce.exists_isPath ⟨x,xe⟩ ⟨y,he⟩
  let q : G.Walk x y := p.map (Embedding.induce E).toHom
  have inside : {z | z ∈ q.support} ⊆ E := by
    intro z hz
    change z ∈ (p.map (Embedding.induce E).toHom).support at hz
    rw [Walk.support_map] at hz
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hz
    exact u.property
  have ba := inside.trans (ed.trans da)
  refine ⟨_,ba,x,xX,y,yY,q,path.map Subtype.val_injective,rfl,ba.trans sub,?_,?_⟩
  · rw [← xd]
    apply Subset.antisymm (inter_subset_inter_left _ (inside.trans ed))
    rw [xd]
    exact singleton_subset_iff.mpr ⟨q.start_mem_support,xX⟩
  · rw [← ye]
    apply Subset.antisymm (inter_subset_inter_left _ inside)
    rw [ye]
    exact singleton_subset_iff.mpr ⟨q.end_mem_support,yY⟩

/-- Move a linkage into the ambient graph by an injective graph map
before trimming. Injectivity is what keeps distinct paths disjoint.
The original target of each path remains on the trimmed arm. -/
lemma of_mapped {W : Type*} {H : SimpleGraph W} (f : H →g G)
    (inj : Function.Injective f) (inside : ∀ v, f v ∈ S)
    (R : Grid.Linkage H (f ⁻¹' X) (f ⁻¹' Y) m) :
    ∃ A : Fin m → Set V, ∃ s, Arms G X Y A s ∧ ∀ j, A j ⊆ S := by
  obtain ⟨a,b,p,ends,disj⟩ := R
  let D (j : Fin m) := {v | v ∈ ((p j).map f).support}
  have back {j : Fin m} {z : V} (h : z ∈ D j) : ∃ v ∈ (p j).support, f v = z := by
    change z ∈ ((p j).map f).support at h
    rw [Walk.support_map] at h
    exact List.mem_map.mp h
  have each (j : Fin m) : ∃ B ⊆ D j, ∃ x ∈ X, (G.induce B).Connected ∧
      f (b j) ∈ B ∧ B ∩ X = {x} :=
    trim ((p j).map f).connected_induce_support ((p j).map f).end_mem_support
      ⟨f (a j),((p j).map f).start_mem_support,(ends j).1⟩
  choose A sub s _ conn target rim using each
  refine ⟨A,s,⟨conn,rim,fun j => ⟨_,target j,(ends j).2.1⟩,?_⟩,?_⟩
  · intro i j ne
    apply Set.disjoint_left.mpr
    intro z hi hj
    obtain ⟨u,hu,rfl⟩ := back (sub i hi)
    obtain ⟨v,hv,eq⟩ := back (sub j hj)
    exact disj i j ne u hu (inj eq ▸ hv)
  · intro j z hz
    obtain ⟨u,_,rfl⟩ := back (sub j hz)
    exact inside u

/-- A linkage in the whole graph supplies the required disjoint arms. -/
theorem of_linkage (R : Grid.Linkage G X Y m) :
    ∃ A : Fin m → Set V, ∃ s, Arms G X Y A s := by
  obtain ⟨A,s,arms,_⟩ := of_mapped (X := X) (Y := Y) (Hom.id : G →g G)
    Function.injective_id (fun v => mem_univ v) R
  exact ⟨A,s,arms⟩

/-- An induced linkage supplies arms in the ambient vertex type,
all supported inside the specified set. -/
theorem of_induced
    (R : Grid.Linkage (G.induce S) (Subtype.val ⁻¹' X) (Subtype.val ⁻¹' Y) m) :
    ∃ A : Fin m → Set V, ∃ s, Arms G X Y A s ∧ ∀ j, A j ⊆ S :=
  of_mapped (Embedding.induce S).toHom Subtype.val_injective (fun v => v.property) R

#print axioms Spare
#print axioms trim
#print axioms spare
#print axioms of_mapped
#print axioms of_linkage
#print axioms of_induced

end GNRS.Augment
