"""Build helpers local to the Lean/POSIX binding package."""

load("@rules_lean//lean:defs.bzl", "LeanInfo")


def _toolchain_root(toolchain):
    lean_path = toolchain.lean.path
    if "/bin/lean" in lean_path:
        return lean_path.rsplit("/bin/lean", 1)[0]
    return lean_path.rsplit("/", 1)[0]


def _lean_runtime_headers_impl(ctx):
    toolchain = ctx.toolchains["@rules_lean//lean:toolchain_type"].lean_toolchain
    return [
        CcInfo(
            compilation_context = cc_common.create_compilation_context(
                headers = depset(toolchain.runtime_headers),
                system_includes = depset([
                    _toolchain_root(toolchain) + "/" + toolchain.lean_include,
                ]),
            ),
        ),
    ]


lean_runtime_headers = rule(
    implementation = _lean_runtime_headers_impl,
    toolchains = ["@rules_lean//lean:toolchain_type"],
    provides = [CcInfo],
)


def _lean_generated_c_file_impl(ctx):
    matches = [
        file
        for file in ctx.attr.dep[LeanInfo].c_files.to_list()
        if file.short_path.endswith(ctx.attr.module_suffix)
    ]
    if len(matches) != 1:
        fail(
            "expected exactly one generated Lean C file ending in %r, found %s" %
            (ctx.attr.module_suffix, [file.short_path for file in matches]),
        )
    return [DefaultInfo(files = depset(matches))]


lean_generated_c_file = rule(
    implementation = _lean_generated_c_file_impl,
    attrs = {
        "dep": attr.label(mandatory = True, providers = [LeanInfo]),
        "module_suffix": attr.string(mandatory = True),
    },
)
