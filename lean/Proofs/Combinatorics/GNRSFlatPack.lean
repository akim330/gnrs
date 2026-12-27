import Proofs.Combinatorics.GNRSDiscDivide
import Mathlib.Data.Nat.Find

/-!
# Packing jumps from disjoint regions

This is a variant of the dispersed-path packing argument in the Flat
Wall Theorem of Kawarabayashi, Thomas and Wollan. It is tailored to
a family of disjoint buffered windows in a grid. A jump starts in a
window's core and ends outside its buffer. The other endpoint need
not lie in a window at all.

In a maximum packing consider the first possible contacts of unused
cores with any one packed path. Two distinct cores reaching distinct
points of the same path increase the packing, either directly if their
approaches meet, or by splitting that path if the approaches are
disjoint. Hence all such contacts are covered by one vertex or by
excluding one core. No second maximization over auxiliary paths is
needed.
-/

noncomputable section
open scoped Classical
namespace GNRS.Flat
open SimpleGraph Disc

variable {V ι : Type*} {G : SimpleGraph V} {T : Set V}

/-- The buffers are pairwise disjoint. Each core consists of marked
vertices, and the ambient marked set may extend outside the buffers. -/
structure Windows (T : Set V) (ι : Type*) where
  core : ι → Set V
  box : ι → Set V
  inside : ∀ i, core i ⊆ box i
  marked : ∀ i, core i ⊆ T
  apart : ∀ i j, i ≠ j → Disjoint (box i) (box j)

namespace Windows

variable {W : Windows T ι} {i j : ι} {x y z t : V} {U D : Set V}

/-- A marked-to-marked path, given by a connected reserve containing
no other marks. -/
structure Jump (G : SimpleGraph V) (W : Windows T ι) (i : ι) (x y : V) (U : Set V) : Prop where
  start : x ∈ W.core i
  finish : y ∈ T
  far : y ∉ W.box i
  conn : (G.induce U).Connected
  left : x ∈ U
  right : y ∈ U
  pure : ∀ v ∈ U, v ∈ T → v = x ∨ v = y

/-- A packed path carries an actual simple chain for the splitting
argument. Only a subset of the original reserve need be retained. -/
structure Arc (G : SimpleGraph V) (W : Windows T ι) where
  id : ι
  x : V
  y : V
  path : List V
  line : Line G x y path
  jump : W.Jump G id x y (nodes path)

variable {a b : W.Arc G} {P : Finset (W.Arc G)}

abbrev Arc.carrier (a : W.Arc G) := nodes a.path

theorem Jump.trim (h : W.Jump G i x y U) :
    ∃ a : W.Arc G, a.id = i ∧ a.carrier ⊆ U := by
  obtain ⟨L,l,sub⟩ := (Via.along h.conn (Set.Subset.refl _) h.left h.right).line
  exact ⟨⟨i,x,y,L,l,h.start,h.finish,h.far,l.conn,l.start,l.finish,
    fun v hv => h.pure v (sub hv)⟩,rfl,sub⟩

/-- Only one path is allowed from any one core. -/
def Packed (P : Finset (W.Arc G)) : Prop :=
  ∀ ⦃a b⦄, a ∈ P → b ∈ P → a ≠ b → a.id ≠ b.id ∧ Disjoint a.carrier b.carrier

/-- No packing may be larger. -/
structure Best (P : Finset (W.Arc G)) : Prop where
  packed : Packed P
  max : ∀ Q : Finset (W.Arc G), Packed Q → Q.card ≤ P.card

/-- A new core is considered only if its entire buffer avoids all
old endpoints. -/
def Fresh (P : Finset (W.Arc G)) (i : ι) : Prop :=
  ∀ a ∈ P, a.x ∉ W.box i ∧ a.y ∉ W.box i

theorem Fresh.new (h : Fresh P i) (ha : a ∈ P) : i ≠ a.id := by
  intro eq
  exact (h a ha).1 (eq.symm ▸ W.inside a.id a.jump.start)

/-- A connected approach to z from core i, stopping immediately
before z. The approach is private to this witness, and is disjoint
from all the packed paths. -/
structure Approach (P : Finset (W.Arc G)) (i : ι) (z x : V) (U : Set V) : Prop where
  fresh : Fresh P i
  start : x ∈ W.core i
  conn : (G.induce U).Connected
  left : x ∈ U
  pure : ∀ v ∈ U, v ∈ T → v = x
  free : ∀ a ∈ P, Disjoint U a.carrier
  contact : ∃ u ∈ U, G.Adj u z

/-- The contact relation on one packed path. -/
def Contact (P : Finset (W.Arc G)) (a : W.Arc G) (i : ι) (z : V) : Prop :=
  z ∈ a.carrier ∧ ∃ x U, Approach P i z x U

/-- Add a jump disjoint from everything in the packing. -/
theorem Packed.add (h : Packed P) (jump : W.Jump G i x y U)
    (new : ∀ b ∈ P, i ≠ b.id) (free : ∀ b ∈ P, Disjoint U b.carrier) :
    ∃ a : W.Arc G, a.id = i ∧ a.carrier ⊆ U ∧ a ∉ P ∧ Packed (insert a P) := by
  obtain ⟨a,eq,sub⟩ := jump.trim
  refine ⟨a,eq,sub,fun ha => new _ ha eq.symm,?_⟩
  intro b c hb hc ne
  rcases Finset.mem_insert.mp hb with rfl | hb₁ <;> rcases Finset.mem_insert.mp hc with rfl | hc₁
  · exact (ne rfl).elim
  · exact ⟨fun e => new _ hc₁ (eq.symm.trans e),(free _ hc₁).mono_left sub⟩
  · exact ⟨fun e => new _ hb₁ (eq.symm.trans e.symm),((free _ hb₁).mono_left sub).symm⟩
  exact h hb₁ hc₁ ne

theorem Best.no_add (h : Best P) (jump : W.Jump G i x y U)
    (fresh : Fresh P i) (free : ∀ a ∈ P, Disjoint U a.carrier) : False := by
  obtain ⟨a,_,_,out,ok⟩ := h.packed.add jump (fun _ => fresh.new) free
  have size := h.max _ ok
  rw [Finset.card_insert_of_notMem out] at size
  omega

/-- Two approaches from distinct fresh cores must already be disjoint,
or their union would give one more jump between those cores. -/
theorem Best.apart (h : Best P) (ij : i ≠ j) (u : Approach P i z x U)
    (v : Approach P j t y D) : Disjoint U D := by
  apply Set.disjoint_left.mpr
  intro a hu hv
  have out : y ∉ W.box i :=
    fun e => Set.disjoint_left.mp (W.apart i j ij) e (W.inside j v.start)
  apply h.no_add (x := x) (y := y) (U := U ∪ D) _ u.fresh
    (fun b hb => Set.disjoint_union_left.mpr ⟨u.free b hb,v.free b hb⟩)
  refine ⟨u.start,W.marked _ v.start,out,
    induce_union_connected u.conn.preconnected v.conn.preconnected ⟨a,hu,hv⟩,
    .inl u.left,.inr v.left,?_⟩
  rintro b (hb | hb) mark
  · exact .inl (u.pure _ hb mark)
  exact .inr (v.pure _ hb mark)

/-- Join the approach to the half of its target carrying the desired
old endpoint. -/
private theorem Approach.extend (u : Approach P i z x U) {L : Set V} {w : V}
    (c : (G.induce L).Connected) (hz : z ∈ L) (hw : w ∈ L)
    (mw : w ∈ T) (out : w ∉ W.box i) (only : ∀ b ∈ L, b ∈ T → b = w) :
    W.Jump G i x w (U ∪ L) := by
  obtain ⟨a,ha,az⟩ := u.contact
  refine ⟨u.start,mw,out,connected_induce_union u.conn.preconnected c.preconnected ha hz az,
    .inl u.left,.inr hw,?_⟩
  rintro b (hb | hb) mark
  · exact .inl (u.pure _ hb mark)
  exact .inr (only _ hb mark)

/-- Splitting the old path gives two disjoint new jumps. -/
private theorem Best.split (h : Best P) (ha : a ∈ P) (ij : i ≠ j)
    (u : Approach P i z x U) (v : Approach P j t y D)
    (ord : List.Sublist [z,t] a.path) : False := by
  obtain ⟨L,R,s⟩ := a.line.pair ord
  have l : W.Jump G i x a.x (U ∪ L) := by
    apply u.extend s.ca s.lx s.la (W.marked _ a.jump.start) (u.fresh _ ha).1
    intro b hb mark
    exact (a.jump.pure _ (s.left hb) mark).resolve_right
      (fun e => Set.disjoint_left.mp s.apart hb (e.symm ▸ s.rc))
  have r : W.Jump G j y a.y (D ∪ R) := by
    apply v.extend s.cb s.rz s.rc a.jump.finish (v.fresh _ ha).2
    intro b hb mark
    exact (a.jump.pure _ (s.right hb) mark).resolve_left
      (fun e => Set.disjoint_left.mp s.apart (e.symm ▸ s.la) hb)
  have dis : Disjoint (U ∪ L) (D ∪ R) := Set.disjoint_union_left.mpr
    ⟨Set.disjoint_union_right.mpr ⟨h.apart ij u v,(u.free a ha).mono_right s.right⟩,
      Set.disjoint_union_right.mpr ⟨((v.free a ha).mono_right s.left).symm,s.apart⟩⟩
  have keep : Packed (P.erase a) := fun _ _ hb hc =>
    h.packed (Finset.mem_of_mem_erase hb) (Finset.mem_of_mem_erase hc)
  have safe (b : W.Arc G) (hb : b ∈ P.erase a) : Disjoint a.carrier b.carrier :=
    (h.packed ha (Finset.mem_of_mem_erase hb) (Finset.mem_erase.mp hb).1.symm).2
  obtain ⟨b,eq,sub,out,ok⟩ := keep.add l
    (fun _ hb => u.fresh.new (Finset.mem_of_mem_erase hb))
    (fun b hb => Set.disjoint_union_left.mpr
      ⟨u.free _ (Finset.mem_of_mem_erase hb),(safe b hb).mono_left s.left⟩)
  have free (c : W.Arc G) (hc : c ∈ insert b (P.erase a)) :
      Disjoint (D ∪ R) c.carrier := by
    rcases Finset.mem_insert.mp hc with rfl | he
    · exact dis.symm.mono_right sub
    exact Set.disjoint_union_left.mpr
      ⟨v.free _ (Finset.mem_of_mem_erase he),(safe c he).mono_left s.right⟩
  have new (c : W.Arc G) (hc : c ∈ insert b (P.erase a)) : j ≠ c.id := by
    rcases Finset.mem_insert.mp hc with rfl | he
    · exact fun e => ij (e.trans eq).symm
    exact v.fresh.new (Finset.mem_of_mem_erase he)
  obtain ⟨_,_,_,out',ok'⟩ := ok.add r new free
  have size := h.max _ ok'
  rw [Finset.card_insert_of_notMem out',Finset.card_insert_of_notMem out,
    Finset.card_erase_add_one ha] at size
  omega

/-- For two distinct fresh cores, all contacts on a fixed member of
the packing coincide. -/
theorem Best.contact_eq (h : Best P) (ha : a ∈ P) (ij : i ≠ j)
    (left : Contact P a i z) (right : Contact P a j t) : z = t := by
  obtain ⟨hz,x,U,u⟩ := left
  obtain ⟨ht,y,D,v⟩ := right
  by_contra ne
  rcases Disc.pair_or (L := a.path) hz ht ne with ord | ord
  · exact h.split ha ij u v ord
  exact h.split ha ij.symm v u ord

/-- Traverse the new jump from the fresh core until the packing is
encountered. Working with the reachable set outside the packing
avoids choosing a specific first path. -/
theorem Best.hit (h : Best P) (jump : W.Jump G i x y U) (fresh : Fresh P i) :
    ∃ a ∈ P, ∃ z ∈ U, Contact P a i z := by
  let X := {v ∈ U | ∀ a ∈ P, v ∉ a.carrier}
  have hx : x ∈ X := by
    refine ⟨jump.left,?_⟩
    intro a ha mem
    rcases a.jump.pure x mem (W.marked _ jump.start) with e | e
    · exact (fresh a ha).1 (e ▸ W.inside _ jump.start)
    exact (fresh a ha).2 (e ▸ W.inside _ jump.start)
  let C := part G X x
  have sub : C ⊆ X := part_sub G X x
  have conn : (G.induce C).Connected := part_connected G hx
  have start : x ∈ C := mem_part G hx
  have free (a) (ha : a ∈ P) : Disjoint C a.carrier :=
    Set.disjoint_left.mpr (fun _ hc => (sub hc).2 a ha)
  have away : y ∉ C := fun e => h.no_add
    ⟨jump.start,jump.finish,jump.far,conn,start,e,fun v hv => jump.pure v (sub hv).1⟩ fresh free
  have only (v) (hv : v ∈ C) (mark : v ∈ T) : v = x :=
    (jump.pure v (sub hv).1 mark).resolve_right (fun e => away (e ▸ hv))
  by_contra! bad
  apply away
  apply propagate (P := fun v => v ∈ C) jump.conn jump.left start _ jump.right
  intro u _ v hv edge hu
  apply part_closed hu _ edge
  refine ⟨hv,fun a ha mem => ?_⟩
  exact bad a ha v hv ⟨mem,x,C,fresh,jump.start,conn,start,only,free,u,hu,edge⟩

/-- Record one exceptional core and one exceptional vertex for each
path. All other fresh contacts can only occur at the chosen vertex. -/
theorem Best.exception (h : Best P) (a : W.Arc G) (ha : a ∈ P) :
    ∃ i z, ∀ j t, Contact P a j t → j = i ∨ t = z := by
  by_cases hit : ∃ i z, Contact P a i z
  · obtain ⟨i,z,first⟩ := hit
    refine ⟨i,z,?_⟩
    intro j t second
    exact or_iff_not_imp_left.mpr (fun ne => h.contact_eq ha ne second first)
  exact ⟨a.id,a.x,fun j t e => (hit ⟨j,t,e⟩).elim⟩

#print axioms Best.contact_eq
#print axioms Best.hit
#print axioms Best.exception

end Windows
end GNRS.Flat
