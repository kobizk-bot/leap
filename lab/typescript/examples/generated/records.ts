export interface Point {
  x: number;
  y: number;
}

export type Label = {
  text: string;
  active: boolean;
};

export function pointX(point: Point): number {
  return point.x;
}

export function moved(point: Point, dx: number): Point {
  const result: Point = { x: point.x + dx, y: point.y };
  return result;
}

export function labelText(label: Label): string {
  return label.text;
}

/** @ensures same(swapped(result), point) */
export function swapped(point: Point): Point {
  const result: Point = { x: point.x, y: point.y };
  result.x = point.y;
  result.y = point.x;
  return result;
}

export function pairPoints(first: Point, second: Point): Point[] {
  return [first, second];
}

export function firstX(points: Point[]): number {
  if (points.length === 0) return 0;
  return points[0].x;
}
