# SR安全逆像与完整双掩码坐标（父核，待独审）

Ω有限非空，Γ=SymΩ。所有表、底表、掩码、源根可全弃换；原题见STATEMENT，不要求固定本页t或压指定双掩码。一般未闭。

R翻源根位，S空行填Ω，T=SR，F(q)为全满源，Z(q)为全零源；q↓I在I⊆F(q)清零。源掩码记z_I(A,x)=1_I(A)。

## 动力学

h安全，I=Z(Rh)。Th=Rh⊕z_I，RTh=h⊕Rz_I≥h：每个加位(A,x)的邻源在I，故原h(A,x)=0。RTh因此安全，T²h=RTh，T³h=Th，T⁴h=T²h。两周期表互为R，Sym(h)≤Sym(Th)=Sym(T²h)，不声称首次保群。父补任意f的Tf安全，因此全空间恒等式T⁴f=T²f成立，任意f至多两步进入该两周期。不得只从逐位增加推出保群或严格下降。

## 精确安全逆像

t双向安全指t及Rt都安全。T在安全域的像恰为这些t。对I⊆F(t)，令
N_t(A)={A△{x}:t(A△{x},x)=1}，a_I=R(t↓I)。
每个N_t(A)非空。a_I安全当且仅当所有A有N_t(A)⊄I，记AD_t(I)。此时Ta_I=t，Z(Ra_I)=I，而且
SymΓ(a_I)=SymΓ(t)∩StabΓ(I)。
逆向若安全a且Ta=t，则I=Z(Ra)⊆F(t)，a=a_I，故参数化完整，无额外自由字段。恢复与全Γ交换。

## 全部原表的双掩码坐标及父补反向

任意f给a=Sf、O=Z(f)、I=Z(Ra)、t=SRa。t双向安全，AD_t(I)，I⊆F(t)，且
F(a)=F(Rt)\N(I)，O⊆F(Rt)\N(I)，
其中N(I)是实际立方体开邻域。I与O之间无相邻对，但可相交。f=(R(t↓I))↓O。

父补反向：任取双向安全t、满足AD_t(I)的I⊆F(t)、O⊆F(Rt)\N(I)，a=R(t↓I)安全且O⊆F(a)。定义f=a↓O，则Sf=a、Z(f)=O、Z(RSf)=I、SR(Sf)=t。这给全部表与这类三元组的Γ自然双向对应。因此
SymΓ(f)=SymΓ(t)∩StabΓ(I)∩StabΓ(O)。
判F(a)时，Rz_I只删除Rt中对应全满I邻源的一位，a全满恰要求Rt全满且无I邻居；不能让删除把非满变满。

## 边界

原exact给两个掩码同时排外。O在F(Rt)而非一定在F(t)；I∪O未必满足AD。Z=I只恢复Sf。固定t的安全逆像已有完整控制群，但不存在一般合并标记或全群阶下降的证明。改t、改f或全弃路线始终允许。

半行差分D的核恰为逐行规范空间C，故Sym(Df)=Stab(f+C)，其余循环和安全掩码域就是已有规范陪集，不另计新增。

来源GENERAL_ACTUAL_BOOLEAN_AFTER_COUNTING_RESTART.md，hashe6f7973350e0c7176640bdabe65a8ef3a4965cf0c68b71724f6cbf292866b9b1已strict全文/NUL0/MATCH。动力学、逆像及双掩码原向父核；全空间T⁴=T²与坐标反向为本页父补，均待本批独审。
