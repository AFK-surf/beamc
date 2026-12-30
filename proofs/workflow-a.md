# 工作流 A：顶层通用定理 `certified Ok ⇒ EndToEndObligations`（V5，草稿 v1，15:45 UTC）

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
| `literalsTotal` | `CompileSpec` + `linkTable` → 每个字面量都转得出值 | 解码器 fail-closed：缺原子、flags>1 的 native record、键值数不等直接 `CompileError` | D／E1 | 无（**今天对一般程序为假**） | Rust 改动 + `decode_module` 抽取重做 |
| `sourceProjects` | `lift_prepare` Ok + `linkTable` + `InFragment` → `projectModules` some | 参考前端在片段上的全性：E1 DECODE-PROJ 清单（142 live opcode = 52 组 + 10 lifter 拒 + 80 逐个全性；`wait` 的 `"infinity" ∈ st.core.atom_table` 编译器引理，`test_arity` 由 `validate` fail-closed 限 u32） | D／E1 | F0；12-13 06:00 | 片段定义；`literalsTotal` 在证明内部调用 |
| `inFragment`（顶层前提 → 字段） | `compile_inFragment`（见下节） | 片段检查 fail-closed（`Top/FragmentDecide.lean` `CompileSpec.inFragment_decided`） | D／E1 | 陈述 12-11 23:00；证明 12-12 16:00（U1 日期 12-12 10:00 前另报） | S6/S7 等 #1148 |
| `reflectionAttach` | `module_reflection::attach` 只改导出表头 marker 与 rodata 尾部追加；读出的 `Image` 其余字段等于 `encode_program` 的 | `attach` 抽取（今天未抽取，挂 `META-EXTRACT-ENCODE`） | D／C3 | Draft 12-12 18:00，Ready 12-12 20:00（含抽取工期待 C3 确认） | `attach` 的 Aeneas 抽取 |
| `bootExported` | `boot obj call …` → `SourceBoot` | 加载器模型：boot 只在 `obj.entries` 起，entries 由编码器导出表来 | A（加载器模型）+ D／E1 | F0 | `BootsAtExports`、编码器导出表规格 |
| `exportsEntered` | 源导出 → `obj.entries` 有入口 | 编码器导出表完整（`encode_program` 抽取侧的引理） | E1 + E | F0 | ENCODE 侧导出表引理 |
| `liftLinks` | `lift_program` Ok → `LiftSsaExt.program … = some _` | lifter 输出的链接全性 | D／C3 | F0 | — |
| `liftHop` | `Stmt.liftHop`（Front C G0 形状：`call.entry (project lifted) = some s` ∧ `SourceBoot` → `SafeHop` 自 `State.initial s …`，无 native 模型）；字段由 `liftHop_all` + `entries` + `liftProject` 推出（已证） | `Top/LiftHopGeneric.lean`：`liftHop_generic`（parts 组合，无 sorry）→ 闭合 `liftHop_all`；parts：`PlacementDecodes`（G3b）、`FamilySites` 各族（jump/arith/call/frame/try：Front C；receive：C2；binary：C3；map/select：F-A；record/bif：F-B）、`FoldedHopAll`（`LinksAll`/`RepresentableAll`/`ProjectsAll`/`EntryAll` 12-16 已删，见 SCOPE_REJECT NARROW）/`StopsAll`/`ResumesAll` | D／Front C | G0 12-11 17:00 Ready；全部 12-14 04:00（G4/G7 换人则 12-13 12:00，C3 定） | `fragment` 行（`CertifiedRun → InFragment`，E1）；L1 保持 `blockPc` 布局（G1、G3b） |
| `inputLinks` | `lift_program` Ok → `programExt` some | `CoreToFullSsa` 覆盖（D1） | D／Front C | F0 | D1 |
| `liftProject` | → `project lifted = input` | `liftProject_of_program`（域内已通用）+ L1 | D／Front C | 通用（在 `CoreToFullSsa.program` 域内） | L1 等价 |
| `entries` | boot → 有效导出调用 ∧ 初始状态 | 加载器模型 + lifter 入口表 | A + D | F0 | `bootExported` |
| `optimizer` | `certified mode = false → …` | 认证构建下不跑优化器，结论空真 | — | **通用，已可证**（`certified_certifiedMode`） | 无 |
| `backend.lowLinks` | `lower_program` Ok → `programExt` some | C2 | D／C2 | F0 | D1 |
| `backend.lowHop` | `lower_program` Ok → `StageResumable` | C2 L1–L6 | D／C2 | F0（`f0_lowHop`，四个具名前提） | L1–L6 |
| `backend.fns` / `spAt` / `place` / `frameRA` / `frames` / `retAddr` / `retained` / `opAddr`（[W]） | 由 `st.low` / `st.mach` / `img` 构造 | 骨架里直接定义 | A | — | 定义要和下面的 [G] 对上 |
| `backend.fnsPipeline` | `Stmt.fnsPipeline`：现字段类型，`fns` = 按下标配对 `st.low`/`st.mach` | `fnsPipeline_general` | B／V2（C2 给 `lower_program` 函数名唯一性） | 12-12 18:00 | `strictOk` |
| `backend.selectionRoots` | `Stmt.selectionRoots`：`SelectionRootsSound`，`spAt`/`place` 由 FullSsa 状态 + 选择器数据算出（V2 `feat/v2-general-witness` 12-12 12:00） | `selectionRoots_general` | B／V2；P1 引擎可靠性（E6）、P2 线性模板行 | 线性 12-13 18:00；全部 12-16 12:00 | `strictOk`（R0 20:30） |
| `backend.encodedRows` | E6 直接推出 `P_B2 img.stackMap (retAddr f) (retained f) …`；`retAddr` = 抽取输出 `sp_pcs`，`retained` = 行是否保留 | `verify_encoded` V1.9 | E／V1b | 陈述 12-11 20:00；抽取 12-12 16:00（B1a）；证明 12-12 20:00 | `out ↔ img` 桥（A） |
| `backend.frameReturns` | **SHAPE-1**：`frameRA := retAddr ∘ spAt`，只证 `retained f i = true`；native 第 d 层 RA = `retAddr f i` 移入 `Stmt.machSim` 具名子条款 `machSim_raPhys`（OPEN `MACHSIM-RA-PHYS`，随 `machSim` 关） | `frameReturns_general` | B／V2 | 12-14 18:00（S4） | — |
| `backend.collectorReads` | reachable → `frames s = stackMap` | 取 `frames` 为收集器读到的行，构造即成立；语义转移到 `compose`（R-GC-1） | A（构造）／B | 无 | — |
| `backend.encodedOps` | **改为逐步**：`StepEncoded block run ops (stepAddr i j) step`（#1242 `Sim/MachToIsa/StepEncoded.lean`），`stepAddr` = E2 `step_addrs`，配 E1 `StepsCover` | `verify_encoded_sound : verify_encoded prog out w = ok ⇒ EncodedFacts`（E1–E5）+ Front B 规则引理 | E／V1b（Rust）、Front B（Lean） | x86 kind-0 12-12 06:00；a64 12-12 18:00；融合规则 12-13 18:00 / 12-14 06:00 / 12-14 22:00 | #1242 合入；`OPAQUE_RULES` 清零（B2 12-13 20:00） |
| `backend.redsSites` | **改为取自 `img`**：E7（`out.reds_sites` = 检查步地址集，每处在 `out.text` 解码为检查序列）+ E8（对象 `.text` = `out.text`）+ A 的桥（`img.redsSites = out.reds_sites`、`img.text = out.text`）+ 模型前提「可达状态代码段不被改写」；`DriverAgrees` 不变（对象里没有 reds 表） | `verify_encoded`（#1230） | E／V1b；桥与前提 A | 随 E 批次 | — |
| `compose` | **SHAPE-2**：拆成 `Stmt.machSim`（MachEv ⇒ lowered FullSsa 的 RankedSimulation，帧栈与根同步，只读 B 字段，含 `machSim_raPhys`）+ `Stmt.nativeMachEv`（native ⇒ MachEv，读 `img`、`StepEncoded`、`redsSites`）+ 组合引理（A：含 `GcCovered`、R-GC-1 接线） | `machSim_general`、`nativeMachEv_general` | `machSim`：B／V2（P1、B3、P2、RC）；`nativeMachEv`：E／K2（主控 12-11 17:20 裁定 (a)，G2/G4 不让路）；组合：A | `machSim` 12-16 12:00；`nativeMachEv` 陈述 12-12 08:00、证明 12-15 12:00 | S5 异常边另加 `machSim` 子条款（C1a/C1b 后） |

## 15:45 对齐结果

- **头条判定**：`General.stages.tsv`（fail-closed）在 `40b6d564` 上：已证 `certOpt_all`、`optimizer_all`；其余为保留名（陈述是 `GeneralObligations` 的字段，全仓无 `sorry`）；头条 0。
- **C（LV）**：certified build 不欠（优化器不跑），两行已证。
- **`strictOk`**：R0（20:30 Ready）给 `compile_program_with` 认证分支加 `check_program_strict … = ok`；R0 合入并重抽后 A 在 `CompileSpec` 加 `strictOk`，B 四条只从它取前提。
- **F（门禁）**：不提供引理；SF bench 按 tsv 判定。

## 今天的形状只能逐程序给出、必须先改定义的字段（已定改法见上表）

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

## `linkTable` 进 `EndToEndObligations.compilation`（主控 12-11 17:25 同意）

- 问题：`literalsTotal`、`sourceProjects` 原先对任意 `model.link` 陈述；`names = []` 时原子字面量转成 `none`，两字段为假，通用引理不可能证出。
- 修法：`compilation` 多收 `model.link.names = st.core.atom_table.val`，即顶层已有的 `linkTable`（`LinkAgrees` 在该 `st` 上给出），`Top.lean` `compile_program_sound` 原样下传。PREMISES 不变，不新增信任。
- 真实对象上的见证（R16–R18）：`Top/F0/EndToEnd.lean` `linkF0_premises`：`f0Link.names = stF0.core.atom_table.val`（`rfl`），F0 的 `RunTrace.sound` 也以同一前提调用 `compilation_sound`。

## 头条判定用的最终陈述 `Stmt.endToEnd`（`Top/General.lean`，主控 12-11 17:50 要求）

- `endToEnd_all : Stmt.endToEnd`（`Top/Headline.lean`）：严格构建 `Stmt.endToEndStrict`（x86-64 与 AArch64 两条的合取）与 CUT 构建 `Stmt.endToEndCut`（x86-64）的合取；以下写的是严格那半。任意 `raw`，`prod.driver raw target witness = some obj` ⇒ 可启动性 ∧ `∃ source, SourceOfModules model.link (canonicalOrder raw) source ∧ EndToEndRefines … obj source`。
- 前提只有：`FixedModel prod target`；模型固定条款 `model.Coherent`、`model.InternedAtomsAgree`、`model.BootsAtExports`，以及新的加载器条款 `model.link.names = obj.atoms`（运行时登记对象自带的 `beamc_atom_table`，与程序无关）。
- 由「认证构建 Ok」在证明里推出、不再作前提：
  - `LinkAgrees`（认证 run 上）：加载器条款 + `DriverAgrees`（新增 `obj.atoms = img.atoms`）+ `imageAtoms_general`（`IMAGE-ATOMS`，E／V1b，挂 `META-EXTRACT-ENCODE`）；
  - `InFragmentAll`：`inFragment_general`（E1）；
  - `EndToEndObligations`：`openObligations_general`。
- 定义改动：`Image` 加字段 `atoms`（`Image.ofCompiled` 取 `CompiledTables.atoms`，F0 表已有）；`DriverAgrees` 加 `obj.atoms = img.atoms`。
- `endToEndStrict_all = endToEndStrict_of_obligations generalObligations`（`Top/Closure.lean`）。`certifiedObligations_all` 降为中间段 `obligations`。
- `imageAtoms`：属主 V1b。`check_atoms` 可靠性引理 12-12 08:00，拼成 `img.atoms = st.core.atom_table.val` 12-12 20:00。「`verify_encoded_layout = ok`」与 `img = Image.ofCompiled out` 挂 `META-EXTRACT-ENCODE`（认证构建走 `beamc-driver` `pipeline.rs:1984` `assemble_verified` 分块校验，分块 ≡ 单块 `verify_encoded_layout` 属驱动侧论证，同 `DRIVER-PIPELINE`）。`st.mach` 原子表 = `st.core` 原子表这一环由 A 从 `CompileSpec` 给出。
- `encodedRows`：#1259 `EncodeVerify.EncodedRowsSound` 形状对上；`retAddr := retOf ∘ retsRow`、`retained := keptOf ∘ retsRow` 见证由 A 在 `backendParts` 构造，同挂上面的 META。
