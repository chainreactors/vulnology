# Vulnology

[English](README.md) | 简体中文

Vulnology 是一个基于 Lean 构建的软件漏洞形式化推理系统。它提供可复用的程序行为模型、用于界定弱点是否成立的形式化谓词，以及将这些定义与其安全后果相连接的机器验证定理。

## 形式化系统

形式化从待分析的行为与安全性质出发。例如，迁移系统模型将漏洞定义为“存在一条有限执行路径，能够到达违反安全谓词的状态”：

```lean
def Vulnerable {State Event : Type} (step : State → Event → State → Prop)
    (safe : State → Prop) (initial : State) : Prop :=
  ∃ events final, Runs step initial events final ∧ ¬ safe final
```

相应的定理证明：若系统初始状态安全，且每一步迁移均保持安全不变式，则不存在此类漏洞执行。Lean 内核直接根据模型与显式前提核验结论；将其应用到具体软件时，还需要额外证明相关实现或观测材料满足该模型的前提。[迁移系统](vulnlib/theories/transition-system.lean)

CWE 语义库是该形式化系统的核心应用之一。它完整形式化了 MITRE CWE 5.0 中全部 844 项活跃软件弱点（排除硬件设计视图 View-1194 及已弃用条目），并包含 View-1000 与 View-1003 的父子分类推导定理、前提失效分离边界，以及覆盖 20 种源码语言/格式的源码绑定验证案例。[CWE 形式化库](vulnlib/cwe/)

## 快速开始

使用 Elan 安装 Lean，并准备 Python 3.10 及以上版本。在仓库目录下运行 `lean` 时，Elan 会依据工具链文件自动选用 Lean 4.19.0。[Lean 安装](https://lean-lang.org/install/) · [锁定工具链](lean-toolchain)

```sh
git clone https://github.com/chainreactors/vulnology.git
cd vulnology
lean vulnlib/theories/transition-system.lean
python tests/check.py --check-inventory
python tests/check.py -j 8
```

## 证明测试

测试运行器会自动预编译 `CWE.Material` 与 `CWE.Provenance`，按登记的模块依赖组装模型，针对源码绑定用例校验源文件 SHA-256 摘要与字节区间，并在独立的 Lean 进程中核验每条证明。可通过 `--lean path/to/lean` 指定 `PATH` 之外的编译器路径，并通过 `-j N` 并发执行。[测试运行器](tests/check.py)

默认冒烟测试覆盖授权控制、整数边界、空指针、引用计数、分类边界与真实源码映射用例。例如，`public-resource` 证明不存在不当授权，而配对的 `public-resource-overclaim` 仅在 Lean 拒绝“缺失授权”的过度断言证明时才通过。[证明用例](vulnlib/cwe/proofs.json) · [拒绝用例](tests/rejections.json)

```sh
python tests/check.py public-resource public-resource-overclaim
python tests/check.py mapped-lookup-source mapped-mutated-source-overclaim
```

其他常用测试模式：

```sh
python tests/check.py --check-inventory        # 校验软件 CWE 覆盖率及 View-1000/1003 父子证明完整性
python tests/check.py --base-corpus -j 8       # 运行离线数学、迁移系统、安全与证据基础测试集
python tests/check.py --all -j 8               # 验证全部已登记的证明与拒绝用例
python tests/check.py --all-source -j 8        # 验证全部已登记的源码映射及源码拒绝用例
python tests/check.py --check-modules -j 8     # 编译检查已登记的 Lean 模块
```

## 仓库结构

- 面向有限执行、观测、材料解码、溯源标注与规范约束的共享 Lean 理论模型：[`vulnlib/theories/`](vulnlib/theories/)
- CWE 5.0 形式化语义库，索引文件将官方条款关联到 Lean 谓词、父子关系证明、模块依赖与源码绑定映射：[`vulnlib/cwe/`](vulnlib/cwe/) · [索引](vulnlib/cwe/index.json) · [目录快照](vulnlib/cwe/catalog.json) · [源码映射](vulnlib/cwe/source-mappings.json)
- 测试运行器、证明拒绝测试集与真实源码夹具：[`tests/`](tests/) · [拒绝用例](tests/rejections.json) · [源码拒绝用例](tests/source-rejections.json) · [测试夹具](tests/fixtures/)

## 参与贡献

可复用的模型与引理应放在 `vulnlib/theories/`，特定 CWE 的定义与关系定理放在 `vulnlib/cwe/`。新增 CWE 模型时，请在索引中登记源文件与依赖，并补充聚焦的正向证明与边界对照用例；当结论依赖特定前提时，请为每条推导定理配套前提失效时的分离边界用例。

## 许可证与来源

Vulnology 代码采用 MIT 许可证。目录快照记录了上游 MITRE CWE 5.0 发布版本。[许可证](LICENSE) · [CWE 目录](vulnlib/cwe/catalog.json)
