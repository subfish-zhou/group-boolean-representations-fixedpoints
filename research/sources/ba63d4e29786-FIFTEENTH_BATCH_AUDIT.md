# 第十五批：逐实际环境轨道与canonical core压缩的FPF验收

父会话先由manager_launch.py/Copilot正常退出通知（proc_454a6125b901）恢复产物并独立验收，随后收到deleg_a2e3906e最终回调。六份当前源码、作者done及父验收快照散列完全一致；manager所述“父checker待验”是其交接时状态，已被父验收完成覆盖，无需重复编译或派发。

另将manager交付的384条依赖路径逐边与父会话Audit日志中的真实type/body依赖图核对：380条body-only、4条含类型边，全部匹配。四条是两个compiledMap_spec到AffineWriteback.compiledMap/selectedColour的路径，未冒称纯body依赖。证据：fifteenth-batch-verification/late-manager-reconciliation.json。

## 实际父验收

已全文读六个新源码：OrbitwiseClosure、OrbitwiseColouring、OrbitwiseActual、OrbitwiseCore、OrbitwiseCoreActual、OrbitwiseFPFAudit。verify_fifteenth_batch.py复制到独占fifteenth-batch-verification/replay-src，按原序-DautoImplicit=false逐源编译并独立leanchecker；六模块及CheckUnifiedOrbitwise均exit0。联合入口实际实例化两类normalized FPFRepresentable和core direct的同载体exact Sym/FPF，联合导入LowDegreeFPF、AllLayerFPF。

第一次父脚本因对所有warning一律拒绝而中止：OrbitwiseClosure编译已exit0，仅有4条未使用Fintype section变量linter提示。已逐条确认其不改变数学类型真实性，将脚本仅允许该明确warning类别；未改冻结Lean源码。最终编译/checker全部通过，不声称零警告。

67项公开声明、含生成项共97项声明类型/公理锥覆盖，16个终点共384个必需依赖关系核验通过。包含局部闭包同轨道、原G源提升、同色板拼接、新RegularNormal/CoprimeAffine生产、实际解码；core终点还真正包含normalCore和正常轨道压缩。公理仅标准三项，无新opaque/unsafe/未证机制；source census各禁用项以及fin_cases/interval_cases为0。486冻结基线文件散列前后相符，交付源码与父重放副本逐字一致。

证据在fifteenth-batch-verification/results.json、source-census.json及各编译/checker日志；脚本verify_fifteenth_batch.py。

## 第一层：非传递拼接已完成

Orbitwise.OrbitwiseStructure(H)仅要求每个实际H轨道上的实际限制像H_i都有正规正则阿贝尔R_i、阿贝尔商和互素阶。它不含色/选择成功字段，不要求整个H作用传递。

局部G像G_i不假定轨道闭。内部取J_i=cl_{H_i}(G_i)，证明J_i轨道闭且与G_i有相同点轨道。各J_i调用真实结构三色生产，同一Fin3直接拼接。全局保色者的各限制落入J_i，由相同点轨道和真实G原像推出逐点hx∈Gx，最后用原全局OrbitClosed恢复G，未丢跨轨道耦合。

OrbitwiseActual内部将H/G取actual imageH/imageG并导出全局轨道闭，提供direct/normalized map、完整Spec、exists及FPFRepresentable。空域由空轨道指标正确处理。

## 第二层：canonical core压缩已完成

Orbitwise.Core.core(H,G)严格定义为(G.subgroupOf H).normalCore，不是caller提供的商。证明normal及≤G后，用已验收normal_compression_perm构造真实N轨道作用像Q和G像B，核仅≤G、不冒称核=N，并保持所有调色板的精确着色等价。

Orbitwise.Core.Structure(H,G)仅要求这个实际Q满足上述逐轨道结构。内部生产商上三色并拉回原X。OrbitwiseCoreActual完整接回实际Boolean map，caller不提供色、图表、G对应或轨道闭证明。

两层direct保留端点安全；normalized保留正次数并在endpointSwapNormalize f上重算全套对象，P/D外冻结相对该正规化函数，decodedSkeleton而非新原始skeleton等式。

## 边界与后续

两个结构性入口已在本次散列快照上父验收；不是一般超可解相对三色，更不是无条件Q2fpf。production及qcertRecoverability_axiom未改。

已实际派发deleg_6a1dfcdb，纯理论研究有限阿贝尔仿射类是否可移除互素性。非主cocycle仅否定平均分裂模板，不能视作相对三色反例；该新命题尚未判定。
