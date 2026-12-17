import ts from 'typescript';
import { dirname, resolve } from 'node:path';

/** Compiler settings for a single source file, using its project when one exists. */
export function compilerOptions(file: string, project: string | undefined): ts.CompilerOptions {
  const config = project ? resolve(project) : ts.findConfigFile(dirname(file), ts.sys.fileExists);
  if (!config) return { strict: true, noEmit: true, types: [], target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext, moduleResolution: ts.ModuleResolutionKind.Bundler, allowImportingTsExtensions: true, allowJs: true, checkJs: false, moduleDetection: ts.ModuleDetectionKind.Force };
  const errors: ts.Diagnostic[] = [];
  const parsed = ts.getParsedCommandLineOfConfigFile(config, { noEmit: true }, {
    ...ts.sys, onUnRecoverableConfigFileDiagnostic: d => errors.push(d),
  });
  errors.push(...parsed?.errors ?? []);
  if (errors.length) throw new Error(formatDiagnostics(errors, config));
  if (!parsed) throw new Error(`${config}:1:1: cannot read project`);
  return parsed.options;
}

export function formatDiagnostics(diagnostics: readonly ts.Diagnostic[], file: string): string {
  return diagnostics.map(d => {
    const p = d.file?.getLineAndCharacterOfPosition(d.start ?? 0);
    return `${d.file?.fileName ?? file}:${(p?.line ?? 0) + 1}:${(p?.character ?? 0) + 1}: ${ts.flattenDiagnosticMessageText(d.messageText, '\n')}`;
  }).join('\n');
}

/** Ambient declarations and declaration signatures have no runtime binding or class element. */
export function erasedDeclaration(node: ts.Node): boolean {
  return ts.isImportEqualsDeclaration(node) && node.isTypeOnly ||
    !!(ts.canHaveModifiers(node) && ts.getModifiers(node)?.some(m => m.kind === ts.SyntaxKind.DeclareKeyword)) ||
    ((ts.isFunctionDeclaration(node) || ts.isMethodDeclaration(node) || ts.isConstructorDeclaration(node) || ts.isAccessor(node)) && !node.body) ||
    (ts.isPropertyDeclaration(node) && !!ts.getModifiers(node)?.some(m => m.kind === ts.SyntaxKind.AbstractKeyword));
}

/** The command-line project selection shared by translation and verification. */
export function projectArgs(args: string[]): { file: string; project: string | undefined } {
  if (args.length === 1 && !args[0].startsWith('-')) return { file: args[0], project: undefined };
  if (args.length === 3 && args[0] === '--project') return { file: args[2], project: args[1] };
  throw new Error('expected [--project tsconfig.json] FILE.ts|FILE.js');
}
