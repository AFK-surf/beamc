# 工作流 A：顶层通用定理 `certified Ok ⇒ EndToEndObligations`（V5，草稿 v0，13:40 UTC）

目标陈述（骨架里的主定理）：

```lean
theorem certified_obligations (fixed : FixedModel isa reds model block prod target)
    (ran : prod.driver raw target witness = some obj) :
    Nonempty (EndToEndObligations isa reds model block prod raw target witness obj)
```

对任意 `raw`。前提只有两样：
- 认证构建返回 `Ok`（`ran`，加上 `compilation` 字段里 `CompileSpec certifiedMode …` 给出的各阶段抽取代码 `Ok`）；
- 一包固定前提 `FixedModel`，内容是关于运行时、加载器、driver 模型的条款，与程序无关。

逐程序的东西一律不进前提。每个字段对应一条引理，前提是「该阶段的校验器接受 / 抽取代码返回 `Ok`」，即从 `CompileSpec` 的相应分量取。

## 字段表

现状一栏的取值：通用＝已有对任意程序的定理；F0＝只有 F0 实例；无＝什么都没有。

| 字段 | 通用陈述（前提 → 结论） | 由谁提供 | 工作流 / 属主 | 现状 | 依赖 |
|---|---|---|---|---|---|
| `driver` | `prod.driver raw … = some obj` → `∃ img, compileProgram certified … = some img ∧ DriverAgrees obj img` | driver 内 `verify_object_tables` fail-closed + driver 模型 | A（固定前提 `FixedModel.driverChecked`，META-DRIVER）／E 给 V1.7d 的 Lean 侧 | 无 | 改成 driver 模型条款后不再逐程序 |
| `literalsTotal` | `CompileSpec` → 每个字面量都转得出值 | 解码器 fail-closed：缺原子、flags>1 的 native record、键值数不等直接 `CompileError` | D／E1 | 无（**今天对一般程序为假**） | Rust 改动 + `decode_module` 抽取重做 |
| `sourceProjects` | `lift_prepare` Ok + `InFragment` → `projectModules` some | 参考前端在片段上的全性 | D／E1 | F0 | 片段定义 |
| `bootExported` | `boot obj call …` → `SourceBoot` | 加载器模型：boot 只在 `obj.entries` 起，entries 由编码器导出表来 | A（加载器模型）+ D／E1 | F0 | `BootsAtExports`、编码器导出表规格 |
| `exportsEntered` | 源导出 → `obj.entries` 有入口 | 编码器导出表完整（`encode_program` 抽取侧的引理） | E1 + E | F0 | ENCODE 侧导出表引理 |
| `liftLinks` | `lift_program` Ok → `LiftSsaExt.program … = some _` | lifter 输出的链接全性 | D／C3 | F0 | — |
| `liftHop` | `lift_prepare` Ok ∧ 投影 ∧ boot → `SafeHop` | lifter 反向模拟（`LiftReverse.Coverage`） | D／Front C | F0 部分 | L1 |
| `inputLinks` | `lift_program` Ok → `programExt` some | `CoreToFullSsa` 覆盖（D1） | D／Front C | F0 | D1 |
| `liftProject` | → `project lifted = input` | `liftProject_of_program`（域内已通用）+ L1 | D／Front C | 通用（在 `CoreToFullSsa.program` 域内） | L1 等价 |
| `entries` | boot → 有效导出调用 ∧ 初始状态 | 加载器模型 + lifter 入口表 | A + D | F0 | `bootExported` |
| `optimizer` | `certified mode = false → …` | 认证构建下不跑优化器，结论空真 | — | **通用，已可证**（`certified_certifiedMode`） | 无 |
| `backend.lowLinks` | `lower_program` Ok → `programExt` some | C2 | D／C2 | F0 | D1 |
| `backend.lowHop` | `lower_program` Ok → `StageResumable` | C2 L1–L6 | D／C2 | F0（`f0_lowHop`，四个具名前提） | L1–L6 |
| `backend.fns` / `spAt` / `place` / `frameRA` / `frames` / `retAddr` / `retained` / `opAddr`（[W]） | 由 `st.low` / `st.mach` / `img` 构造 | 骨架里直接定义 | A | — | 定义要和下面的 [G] 对上 |
| `backend.fnsPipeline` | 由 `fns` 的定义直接成立 | 构造 | A | 无 | `fns` 定义 |
| `backend.selectionRoots` | `select_and_validate` Ok → `SelectionRootsSound` | `verify_selection` 可靠性 | B／V2 | F0 | 共用符号执行引擎 |
| `backend.encodedRows` | `finish` Ok → `P_B2 img.stackMap …` | `verify_encoded` V1.9（行表） | E／V1b | F0（`p_b2_of_fnOk` + decide） | V1.9 |
| `backend.frameReturns` | reachable → 帧的返回地址＝其 safepoint 的 | V2 选择模拟 | B／V2 | F0 | — |
| `backend.collectorReads` | reachable → `frames s = stackMap` | 取 `frames` 为收集器读到的行，构造即成立；语义转移到 `compose`（R-GC-1） | A（构造）／B | 无 | — |
| `backend.encodedOps` | `finish` Ok → 每个 effect op 的字节实现它 | `verify_encoded` V1.9 + 逐 op ISA 引理 | E／V1b、Front B | F0 部分 | **形状问题①** |
| `backend.redsSites` | boot、可达 → `obj.redsSites` 处是检查序列 | Front B／B2 | E | F0 | **形状问题②** |
| `compose` | `GcCovered ∧ DriverAgrees ∧ Coherent → BackendSim` | BACKEND-COMPOSE：MachEv + 第一跳 + GC 模拟 | B／V2（成员 P1、B3、P2、RC） | F0（`f0_backend_simulates` / `_progress`，多个具名前提） | MachEv 一般化、第一跳一般化 |

## 今天的形状只能逐程序给出、必须先改定义的字段

1. **`encodedOps`（ENCODE-FUSED-SHAPE）**：按 op 陈述，但编码器发的是融合步（AArch64 pair/setup、x86 sites），对真实程序为假。
   - 提案：改为按 `Step` 陈述 `StepEncoded`。kind 0 步按 op 陈述；融合步的直线前缀满足一个组块，丢弃 flag 写的前提是 `verify_encoded` 里 fail-closed 检查过的「flags 已死」。
   - 改法已在 scoreboard 行里写明；属主 E（V1b）。
2. **`redsSites`（REDS-SITES-SOURCE）**：`obj.redsSites` 不由编译器决定（`DriverAgrees` 不比对它，对象里也没有这张表）。一般的 `obj` 上，这个字段谈不上「由某个校验器提供」。
   - 提案：`Image.redsSites` 改为由 `img`（编码器输出）给出，`DriverAgrees` 加一项 `obj.redsSites = img.redsSites`；或者事件语义直接从 `obj.text` 识别检查序列，不再查表。
   - 属主 A 定形，E 落地。
3. **`literalsTotal`**：通用陈述今天为假，需要编码器侧 fail-closed（见上表）。可以留在 `OpenObligations` 里，但要先有 Rust 改动。
4. **[W] 字段整体**：`EndToEndObligations : Type`，带见证。通用定理给出 `Nonempty`，见证在证明里从 `st` / `img` 构造，不需要改定义。

## `InFragmentAll` → 编译器 fail-closed（属主 E1，陈述由 A 给）

```lean
-- Rust：decode / lift_prepare 遇到片段外的构造返回 CompileError（每个 SCOPE-FRAGMENT 行一个检查）
theorem compile_inFragment (spec : CompileSpec certifiedMode raw target witness extra st) :
    ∀ i m, st.beam.modules.val[i]? = some m →
      Fragment.InFragment link m (moduleLiterals link st.beam.modules.val i)
```

- `link` 用 `LinkAgrees` 之后的 `link`：names 是编译器的原子表。
- 证明路径：每个 `InFragment` 字段，对应抽取出的 fail-closed 检查的一条 `ok ⇒ 性质` 引理。
- 落地后，顶层前提 `fragment` 删除，PREMISES −1。

## 现有显式前提

| 前提 | 能否由一个加载器模型一次证掉 | 说明 |
|---|---|---|
| `LinkAgrees`（names = 原子表） | 能 | 加载器把对象里的原子表装进运行时；模型写成「`link.names` = `obj.atoms`」（LV #1126 的 `loadsAtoms` 正是这一步），再由 `DriverAgrees` 连到 `img` |
| `FunsAgree` | 能 | 同理，取自对象的函数签名表 |
| `BootsAtExports` | 能 | 「boot = 运行时从 `obj.entries` 起进程」就是加载器模型本身（META-LOAD 留作受信） |
| `InternedAtomsAgree` | 能 | 运行时固定原子表（`erlang` / `load_nif` 的 id）是运行时镜像的事实，放进加载器 / 运行时模型 |
| `Coherent` | 不能（不属加载器） | ABI 事件与运行时 oracle 的一致性，属运行时模型（META-RT），留作显式前提 |
| `InFragmentAll` | 不能（属编译器） | 见上一节，改为 fail-closed 后删除 |
| `prod`（driver / canonicalOrder） | 部分 | 写成 `FixedModel` 的 driver 条款（META-DRIVER），不再逐程序 |

结论：加载器模型 `LoaderModel obj model` 一项可以替换 `LinkAgrees` + `FunsAgree` + `BootsAtExports` + `InternedAtomsAgree`，4 → 1。
