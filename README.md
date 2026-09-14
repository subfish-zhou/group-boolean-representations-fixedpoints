# Q2：布尔置换群研究交接

精简的研究源码与知识快照：一个可重建的 Lean 工程、完整核心证明、精选原稿和按机制整理的研究史。它不是旧服务器的镜像，也不继承历史代理任务。

**先读 [START_HERE.md](START_HERE.md)。一般 Q2fpf 仍未闭，本仓库不宣称已经解决。**

## 当前结论怎样读

- 原 Q2：同一坐标作用上的精确 FPF 或 NONO 析取已有证明。
- 完整 NONO：默认 Lean 入口明确接收 HB 与 DVS 输入；独立 Published 入口用两条文献公理实例化。
- FPF：已有实际正则作用、full wreath、cyclic/ordinary relation、低次数及其他结构家族。其原作用、量词与结构前提不能删除。
- 普通源四色、二闭包相关归约、去互素阿贝尔仿射等后续纸面资产及其审定层级见 [研究状态](research/STATUS.md)；不能一概冒称已形式化。
- 历史 QCert 公理 facade、孔洞和被反驳的分类接口与可信默认入口分离。参见 [信任边界](provenance/TRUST_BOUNDARY.md)。

## 内容入口

- [Lean/](Lean/)：锁定 Lean 4.28.0 / mathlib 的源码、证书及验证脚本。
- [核心论文](papers/core/README.md)：P1 与 P5b 中文全文、P5b 英文扩展原稿及必要修订差分。
- [可编辑总报告](papers/report/README.md)：仓库内自足的 LaTeX 生成与构建。
- [声明地图](research/THEOREM_MAP.md)：数学结果到真实 Lean 声明。
- [研究史](research/HISTORY.md)、[开放问题](research/OPEN_PROBLEMS.md)、[失败路线](research/FAILED_APPROACHES.md)。
- [完整研究来源](research/SOURCES.md)：精选全文，不用摘要代替核心论证。
- [原基线验收](verification/baseline/README.md)：是原始验收证据，不冒充新机器的运行结果。
- [补充分拣与历史恢复](research/HISTORY_SUPPLEMENT.md)：补齐遗漏全文、精选有限数据和历史修订；压缩历史不进入默认数学入口。

## 迁移验收

GitHub独立环境已完成锁定依赖准备、项目冷构建、45个选定公开声明的公理审计及历史隔离检查；报告独立构建也通过。详见[实际迁移回执](verification/MIGRATION_ACCEPTANCE.json)。后续历史补充没有改变已测Lean源码，恢复另行实测。此结论不等于一般Q2fpf已解决，也不代表全库额外leanchecker重放。

## 重建

支持 Linux。先安装 `elan`，再在新 clone 中运行：

```sh
cd Lean
lake exe cache get
cd ..
python3 Lean/scripts/verify_closeout.py --threads 1
```

首次运行按 `Lean/lean-toolchain` 和 `Lean/lake-manifest.json` 获取工具链与公共依赖。不要执行 `lake update` 偷换依赖。`.lake` 由新环境自己生成，不需要旧服务器的目录或项目对象。默认单线程避免并发编译的大内存开销；充足资源下可显式选择最多4线程。

源码/链接/凭据模式检查与测试：

```sh
python3 -m unittest discover -s tests -v
python3 scripts/validate_repository.py
```

完整远端重建由 GitHub Actions 的 **Full verification** 手工工作流执行。以该次 run 的精确 commit、退出状态与证据为准；原基线或缓存命中不是新冷构建声明。最终 PDF 与交接验收记录可通过同一 GitHub Release 交付，不把编译二进制和多轮日志写入日常 Git 历史。

## 保全与许可

原作者为 Ziyu Zhou 的核心稿件保留原字节与署名。Lean 源码沿用其 [Apache-2.0 许可证](Lean/LICENSE) 与各文件通知；研究文稿的权利与引用见 [LICENSES.md](LICENSES.md)。本快照没有给所有历史原稿追加新的统一许可。

旧工作树、依赖缓存、完整聊天、全量 Git 历史与对象库不属于这个接班工作流。未迁移材料不因此自动获准删除：旧服务器清理须另有精确清单及恢复验收。
