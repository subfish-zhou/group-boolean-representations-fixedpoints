# Exact finite-row probe for PSL(2,8) in degree 9, two copies.
LoadPackage("transgrp");;
G := PrimitiveGroup(9,8);;
S9 := SymmetricGroup(9);;
N := Normalizer(S9,G);;
outs := Filtered(Elements(N), x -> not x in G);;
f := First(outs, x -> Order(x)=3);;

Embed := function(p, off, total)
  local l,i;
  l := [1..total];
  for i in [1..9] do l[off+i] := off + (i^p); od;
  return PermList(l);
end;;

gens := GeneratorsOfGroup(G);;
Bgens := [];; Dgens := [];;
for x in gens do
  Add(Bgens,Embed(x,0,18));
  Add(Bgens,Embed(x,9,18));
  Add(Dgens,Embed(x,0,18)*Embed(x,9,18));
od;
B := Group(Bgens);; D := Group(Dgens);;
f18 := Embed(f,0,18)*Embed(f,9,18);;

OnAtom := function(a,g)
  return [Set(List(a[1],x->x^g)),a[2]^g];
end;;
OnPacket := function(P,g)
  return Set(List(P,a->OnAtom(a,g)));
end;;

seed := [[1,2,10,11],3];;
O := Set(Orbit(B,seed,OnAtom));;
dorbs := OrbitsDomain(D,O,OnAtom);;
reps := List(dorbs,x->x[1]);;
MateIndex := function(i)
  local y,j;
  y:=OnAtom(reps[i],f18);
  for j in [1..Length(dorbs)] do if y in dorbs[j] then return j; fi; od;
  Error("mate not found");
end;;
mate := List([1..Length(dorbs)],MateIndex);;
fixed := Filtered([1..Length(dorbs)],i->mate[i]=i);;
cycles := [];; used := Set(fixed);;
for i in [1..Length(dorbs)] do
  if not i in used then
    cyc := [i,mate[i],mate[mate[i]]];;
    Add(cycles,cyc); UniteSet(used,cyc);
  fi;
od;
chosen := Concatenation(fixed,List(cycles,c->c[1]));;
P := Set(Concatenation(List(chosen,i->dorbs[i])));;
StP := Stabilizer(B,P,OnPacket);;
U := Union(P,OnPacket(P,f18),OnPacket(OnPacket(P,f18),f18));;
StU := Stabilizer(B,U,OnPacket);;

Print("G_ORDER=",Size(G)," N_ORDER=",Size(N)," OUTER_ORDER=",Order(f),"\n");
Print("B_ORDER=",Size(B)," D_ORDER=",Size(D),"\n");
Print("SEED=",seed," O_SIZE=",Length(O)," D_ORBITS=",Length(dorbs),
      " FIXED=",Length(fixed)," THREE_CYCLES=",Length(cycles),"\n");
Print("P_SIZE=",Length(P)," STAB_P=",Size(StP),"\n");
Print("U_SIZE=",Length(U)," U_EQUALS_B_ORBIT=",U=O," STAB_U=",Size(StU),"\n");
if Size(StP)=Size(D) and StP=D and U=O and Size(StU)>Size(D) then
  Print("PSL28_UNION_ENLARGEMENT=PASS\n");
else
  Print("PSL28_UNION_ENLARGEMENT=NO_WITNESS_FROM_CANONICAL_ORIENTATION\n");
fi;
QUIT;
