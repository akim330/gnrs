import Proofs.Combinatorics.GNRSRoundClose
import Proofs.Combinatorics.GNRSEarOrder

/-!
# A combinatorial Jordan theorem for flat rotations

Cut the old circuit at a and c and close its first arc by a
return path on the specified side. At b inside the common arc the
predecessor and successor do not change, so a path on the same
side inherits the old sign. At a, exchanging the old predecessor
with the return edge reverses the sign. Thus the opposite open
arc cannot be reached from b without hitting the new circuit.
-/

noncomputable section
open scoped Classical
namespace GNRS.Round
open SimpleGraph Disc Column Spin Set

variable {V : Type*} [Fintype V] {G H : SimpleGraph V}
  {x y z a b c d u v : V} {L M P Q : List V} {A B S T : Set V}

open List
variable {O W : List V}


variable {D : Rotation G} {σ : ℤ}

namespace Indexing
variable (I : Indexing D L) (C : Circuit G L)
  (s : Split L a c M O) (w : Line (I.bank σ) c a (Depth.segment c W a))
  (away : Disjoint (nodes W) (nodes L))
  (J : Indexing D (Depth.segment a M c ++ W))

include I C s w away J

lemma opposite (hb : b ∈ M) (hd : d ∈ O) : J.height d = -σ := by
  have m := s.replace w away
  have live := List.ne_nil_of_mem hd
  obtain ⟨p,po,pa⟩ := s.into_start live
  obtain ⟨v,vm,r⟩ := Split.from_start (a := a) (c := c) (List.ne_nil_of_mem hb)
  obtain ⟨y,n,e,no,nm⟩ := s.arrival w away
  have val := I.named e pa (s.left r) (fun eq => no (eq.symm ▸ po))
    (fun eq => nm (eq.symm ▸ vm)) C
  have conn := Disc.chain_connected (s.chain C) live
  rw [J.sweep conn (s.apart away) (C.edge pa).symm po hd,J.at_vertex n (m.left r),swap,val]

lemma inherited (hb : b ∈ M) (hd : d ∈ O) (bd : Link (I.bank σ) (B \ nodes L) b d)
    (db : d ∈ B) (sep : Disjoint (nodes W) B) :
    J.height d = σ := by
  obtain ⟨u,v,l,r⟩ := s.middle hb
  have out : d ∉ nodes (Depth.segment a M c) := fun h => s.separate h hd
  obtain ⟨T,sub,conn,td,y,ty,e⟩ := bd.leg s.sub db out
  have dis : Disjoint T (nodes (Depth.segment a M c ++ W)) := by
    rw [nodes_append,Set.disjoint_union_right]
    exact ⟨Set.disjoint_left.mpr (fun _ h => (sub h).2),
      sep.symm.mono_left (fun _ h => (sub h).1)⟩
  have off := (sub ty).2
  have val := I.named e (s.left l) (s.left r)
    (fun eq => off (eq.symm ▸ l.left)) (fun eq => off (eq.symm ▸ r.right)) C
  have m := s.replace w away
  have conn' : (G.induce T).Connected := conn.mono (fun _ _ e => I.bound e)
  rw [J.sweep conn' dis (I.bound e) ty td,J.at_vertex (m.left l) (m.left r),val]

omit s w away J

/-- Both links are allowed to contain arbitrary subgraphs in their
reserves. First select just the part following the required side. -/
lemma no_link (o : [a,b,c,d] <+ L)
    (p : Cross (I.bank σ) S (nodes L) a b c d A B) (nz : σ ≠ 0) : False := by
  obtain ⟨M,O,s,hb,hd⟩ := Round.split C.nd o
  obtain ⟨W,w,sub⟩ := route s.ne p.ac.symm
  have away : Disjoint (nodes W) (nodes L) :=
    Set.disjoint_left.mpr fun _ h => (sub h).2
  have sep := p.apart.mono_left (sub.trans sdiff_subset)
  let J := (s.closed w away C I.bound hb).labeling D
  have l := I.opposite C s w away J hb hd
  have r := I.inherited C s w away J hb hd p.bd p.fourth sep
  omega

theorem clear (nz : σ ≠ 0) : Clear (I.bank σ) S L := by
  intro a b c d o t
  obtain ⟨x,y,z,w,A,B,r,u⟩ := t.trim o C.nd
  exact I.no_link C r u nz

theorem no_cross (nz : σ ≠ 0) : Flat.NoCross (I.bank σ) S L.get := by
  intro i j k l ij jk kl A B sa sb ca cb d ai ak bj bl
  exact I.clear C nz ((Ear.four_indices C.nd).mpr ⟨ij,jk,kl⟩)
    ⟨A,B,sa,sb,ca,cb,d,ai,ak,bj,bl⟩


#print axioms opposite
#print axioms inherited
#print axioms no_link
#print axioms clear
#print axioms no_cross

end Indexing
end GNRS.Round
